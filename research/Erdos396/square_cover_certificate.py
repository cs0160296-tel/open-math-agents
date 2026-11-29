"""Reproduce a finite consequence of González-Jiménez & Xarles for Erdős 396.

Three integer affine forms of positive slope cannot exhibit a square at every
index from 0 to 17 between them. This limits one factorization strategy for the
18-term problem. It makes no assumption on the slopes or on the endpoint.

Download the supplementary ZIP from https://doi.org/10.1112/S1461157013000259
and run: python square_cover_certificate.py PATH_TO_ZIP
The computation relies on the published rational-point classifications. It
does not rerun the original elliptic-curve computations or use a Lean kernel.
"""
import argparse
import hashlib
import itertools
import math
import re
import zipfile
from fractions import Fraction
from pathlib import Path

ZIP_HASH = 'ba50b834e2d571f9c39f6ce0939131cfaf961ac3bdb65edd7a22233c25ec6637'
PREFIX = 'JCM121230sup/'
WINDOW = frozenset(range(18))


def signature(indices):
    """Canonical primitive mask under integer translation, dilation, reflection."""
    offsets = [i - min(indices) for i in indices]
    step = math.gcd(*offsets)
    scaled = [i // step for i in offsets]
    direct = sum(1 << i for i in scaled)
    reflected = sum(1 << (max(scaled) - i) for i in scaled)
    return min(direct, reflected)


def possible_masks(archive, size):
    # TBk is a superset: its omitted tuples have only the trivial progression.
    contents = archive.read(PREFIX + f'TB{size}.sage').split(b'=', 1)[1]
    codes = {int(x) for x in re.findall(rb'\d+', contents) if len(x) <= 6}
    return [frozenset(c) for c in itertools.combinations(sorted(WINDOW), size)
            if signature(c) in codes]


def rows_for(archive, selected):
    data = {}
    with archive.open(PREFIX + '5tuples_output.m') as stream:
        for line in stream:
            match = re.fullmatch(rb'<(\d+),\s*\{[^}]*\},\s*true,\s*<(.*)>>,?\s*', line)
            if match and int(match[1]) in selected:
                entries = re.findall(rb'\[([^]]+)\]', match[2])
                data[int(match[1])] = [tuple(map(int, a.split(b','))) for a in entries]
    if set(data) != selected:
        raise ValueError('Missing a published complete five-tuple row')
    return data


def allows_positive_slope(indices, rows):
    # A common positive square scaling does not change affine interpolation.
    for row in rows:
        if len(row) != len(indices):
            raise ValueError('Unexpected rational-point data')
        for values in (row, row[::-1]):
            slope = Fraction(values[-1] - values[0], indices[-1] - indices[0])
            if slope > 0 and all(values[0] + slope*(i-indices[0]) == v
                                 for i, v in zip(indices, values)):
                return True
    return False


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != ZIP_HASH:
        raise ValueError('Input differs from the published archive used here')
    with zipfile.ZipFile(path) as archive:
        eligible = {k: possible_masks(archive, k) for k in (5, 6, 7)}
        six, seven = eligible[6], eligible[7]
        assert (len(six), len(seven)) == (106, 6)
        assert max(len(a | b) for a in seven for b in seven) == 12

        # Q(18)=7 by Theorem 1. A triple cover would have two members of
        # size >= 6, since 7+5+5=17. The first two cover at most 13, so
        # their complement must contain 5, 6 or 7 indices on the third form.
        # Two identical masks cannot cover with the third (7+7<18).
        triples = []
        for a, b in itertools.combinations(six + seven, 2):
            c = WINDOW - (a | b)
            if c in eligible.get(len(c), []):
                triples.append((a, b, c))
        assert len(triples) == 4

        # These three five-subsets exclude every candidate orientation.
        blockers = [(0, 5, 7, 10, 11), (0, 5, 9, 12, 14), (1, 4, 9, 11, 16)]
        rows = rows_for(archive, {signature(x) for x in blockers})
        for x in blockers:
            assert not allows_positive_slope(x, rows[signature(x)])
        for triple in triples:
            blocker = next(x for x in blockers if any(set(x) <= group for group in triple))
            print('Candidate', [sorted(group) for group in triple],
                  'excluded by', blocker, 'in published row', signature(blocker))
    print('All four covers excluded. Three positive-slope forms cover at most 17 indices.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    check(cli.parse_args().archive)
