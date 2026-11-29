import WindowSparsity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

namespace Erdos396MovingCutoff

open Finset Erdos396DigitWeights Erdos396WindowSparsity

private def lowWords (p s : ℕ) : Finset (Fin s → Fin p) :=
  univ.filter fun digits => ∀ j, 2 * (digits j : ℕ) < p

private theorem lowWords_card {p s : ℕ} (hp : 2 ≤ p) :
    (lowWords p s).card ≤ ((p+1)/2)^s := by
  let b := (p+1)/2
  have hb : 0 < b := by dsimp [b]; omega
  let map := fun (digits : Fin s → Fin p) (j : Fin s) =>
    (⟨(digits j : ℕ)%b, Nat.mod_lt _ hb⟩ : Fin b)
  have hcard : (lowWords p s).card ≤ (univ : Finset (Fin s → Fin b)).card := by
    apply card_le_card_of_injOn map
    · intro d _
      exact mem_univ _
    · intro d hd e he h
      funext j
      apply Fin.ext
      have h1 := (mem_filter.mp hd).2 j
      have h2 := (mem_filter.mp he).2 j
      have hm := congrArg Fin.val (congrFun h j)
      change (d j : ℕ)%b = (e j : ℕ)%b at hm
      have dlt : (d j : ℕ) < b := by dsimp [b]; omega
      have elt : (e j : ℕ) < b := by dsimp [b]; omega
      rwa [Nat.mod_eq_of_lt dlt, Nat.mod_eq_of_lt elt] at hm
  simpa [b] using hcard

private def hit (X p i : ℕ) : Finset ℕ :=
  (range X).filter fun n => n%p=i ∧ n.centralBinom.factorization p=0

private theorem hit_card {X p : ℕ} (hp : p.Prime) (s i : ℕ) :
    (hit X p i).card ≤ ((p+1)/2)^s * (X/p^(s+1)+1) := by
  let Q := p^(s+1)
  let tail := fun n => baseDigits hp.pos s (n/p)
  have hcard : (hit X p i).card ≤ ((lowWords p s) ×ˢ range (X/Q+1)).card := by
    apply card_le_card_of_injOn (fun n => (tail n,n/Q))
    · intro n hn
      obtain ⟨hX,_,hz⟩ := mem_filter.mp hn
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro j
        by_contra! hj
        have hj' : p ≤ 2*(n/p^((j : ℕ)+1)%p) := by
          simpa [tail,baseDigits,Nat.div_div_eq_div_mul,pow_succ'] using hj
        have h1 : 1 ≤ highCount (baseDigits hp.pos (s+1) n) := by
          unfold highCount
          have hh := single_le_sum (f := fun k : Fin (s+1) =>
            if p ≤ 2*((baseDigits hp.pos (s+1) n k : Fin p) : ℕ) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ j.succ)
          simpa [baseDigits,hj'] using hh
        have hcount := highCount_le_valuation hp (s+1) n
        omega
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hX).le))
    · intro m hm n hn h
      obtain ⟨_,hm0,_⟩ := mem_filter.mp hm
      obtain ⟨_,hn0,_⟩ := mem_filter.mp hn
      have htail := congrArg Prod.fst h
      have hQ := congrArg Prod.snd h
      change m/Q = n/Q at hQ
      change baseDigits hp.pos s (m/p) = baseDigits hp.pos s (n/p) at htail
      have htail' : m/p % p^s = n/p % p^s := by
        apply baseDigits_inj hp.pos (Nat.mod_lt _ (Nat.pow_pos hp.pos))
          (Nat.mod_lt _ (Nat.pow_pos hp.pos))
        simpa only [baseDigits_mod] using htail
      have hmod : m%Q=n%Q := by
        dsimp [Q]
        simp only [pow_succ',Nat.mod_mul,hm0,hn0,htail']
      rw [← Nat.mod_add_div m Q, hmod, hQ, Nat.mod_add_div]
  rw [card_product,card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ (lowWords_card hp.two_le))


private theorem discounted_digits {q : ℝ} (hq : 0≤q) (hq' : q≤2/3)
    {a b : ℕ} (hab : a≤b) :
    ((b:ℝ)+2)*q^b ≤ ((a:ℝ)+2)*q^a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have h : ((b:ℝ)+3)*q ≤ (b:ℝ)+2 := by
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0≤(b:ℝ)+3 by positivity)]
    calc
      _ = q^b*(((b:ℝ)+3)*q) := by push_cast; rw [pow_succ]; ring
      _ ≤ q^b*((b:ℝ)+2) := mul_le_mul_of_nonneg_left h (pow_nonneg hq _)
      _ ≤ _ := by rwa [mul_comm]

private theorem rho_bounds {p : ℕ} (hp : 2≤p) :
    0 ≤ (((p+1)/2 : ℕ):ℝ)/(p:ℝ) ∧
      (((p+1)/2 : ℕ):ℝ)/(p:ℝ) ≤ 2/3 := by
  have h : (3:ℕ)*((p+1)/2)≤2*p := by omega
  have h' : (3:ℝ)*(((p+1)/2 : ℕ):ℝ)≤2*(p:ℝ) := by exact_mod_cast h
  exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<p)).mpr (by linarith)⟩

private theorem rho_power {p e : ℕ} (hp : 2≤p) (he : 16*e≤p) :
    ((((p+1)/2 : ℕ):ℝ)/(p:ℝ))^e ≤ (16/15)/(2:ℝ)^e := by
  let q := (1:ℝ)/(p:ℝ)
  have hp' : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hbase : 0≤1-q := by
    have h : q≤1 := (div_le_iff₀ hp').mpr (by rw [one_mul]; exact_mod_cast (by omega : 1≤p))
    linarith
  have hmul : (e:ℝ)*q≤1/16 := by
    dsimp [q]
    rw [mul_one_div]
    apply (div_le_iff₀ hp').mpr
    have := (show (16:ℝ)*(e:ℝ)≤p by exact_mod_cast he)
    linarith
  have hbern := one_add_mul_le_pow (a := -q) (by linarith) e
  have hl : (15/16:ℝ)≤(1-q)^e := by
    change 1+(e:ℝ)*(-q)≤(1 + -q)^e at hbern
    rw [← sub_eq_add_neg] at hbern
    linarith
  have hu : (1+q)^e * (1-q)^e ≤ 1 := by
    rw [←mul_pow]
    apply pow_le_one₀ (by positivity)
    nlinarith [sq_nonneg q]
  have hboost : (1+q)^e ≤ 16/15 := by
    have h := mul_le_mul_of_nonneg_left hl (show 0≤(1+q)^e by positivity)
    linarith
  have hrat : (((p+1)/2 : ℕ):ℝ)/(p:ℝ) ≤ (1+q)/2 := by
    have h : 2*(((p+1)/2 : ℕ):ℝ)≤(p:ℝ)+1 := by
      exact_mod_cast (show 2*((p+1)/2)≤p+1 by omega)
    dsimp [q]
    apply (div_le_iff₀ hp').mpr
    field_simp
    linarith
  calc
    _ ≤ ((1+q)/2)^e := pow_le_pow_left₀ (by positivity) hrat _
    _ = (1+q)^e/(2:ℝ)^e := div_pow .. 
    _ ≤ _ := div_le_div_of_nonneg_right hboost (by positivity)


/-- A reciprocal prime sum bounded by the factorial logarithm. -/
private theorem prime_log_budget {Y : ℕ} (hY : 2≤Y) (P : Finset ℕ)
    (hp : ∀ p∈P, p.Prime ∧ p≤Y) :
    (∑ p∈P, Real.log p / p) ≤ 2*Real.log Y := by
  let f := Y.factorial
  have hf : ∀ p∈P, p ∈ f.primeFactors := fun p h => by
    obtain ⟨hprime,hcap⟩ := hp p h
    exact Nat.mem_primeFactors.mpr ⟨hprime,Nat.dvd_factorial hprime.pos hcap,
      Nat.factorial_ne_zero _⟩
  have one_prime (p : ℕ) (h : p∈P) :
      (Y:ℝ)*(Real.log p / p) ≤ 2 * (f.factorization p : ℝ) * Real.log p := by
    obtain ⟨hprime,hcap⟩ := hp p h
    have hdiv : 1≤Y/p := Nat.div_pos hcap hprime.pos
    have hnat : Y≤2*p*(Y/p) := calc
      _ = Y%p+p*(Y/p) := (Nat.mod_add_div ..).symm
      _ ≤ p+p*(Y/p) := Nat.add_le_add_right (Nat.mod_lt _ hprime.pos).le _
      _ ≤ p*(Y/p)+p*(Y/p) := Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left p hdiv) _
      _ = _ := by ring
    have hv : Y/p≤f.factorization p := by
      change Y/p≤Y.factorial.factorization p
      rw [Nat.factorization_factorial hprime (show Nat.log p Y < Nat.log p Y+2 by omega)]
      simpa using (single_le_sum (f := fun i => Y/p^i) (fun _ _ => Nat.zero_le _)
        (show 1∈Ico 1 (Nat.log p Y+2) by simp))
    have hnat' : (Y:ℝ)≤2*(p:ℝ)*((Y/p : ℕ):ℝ) := by exact_mod_cast hnat
    have hlog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      _ ≤ 2*((Y/p : ℕ):ℝ)*Real.log p := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by exact_mod_cast hprime.pos)).mpr
        have t := mul_le_mul_of_nonneg_right hnat' hlog
        nlinarith only [t]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by norm_num)) hlog
  have f_pos : 0 < (f:ℝ) := by exact_mod_cast Nat.factorial_pos Y
  have sum_log : (∑ p∈f.primeFactors, (f.factorization p : ℝ)*Real.log p) = Real.log f := by
    have heq : (f:ℝ) = ∏ p∈f.primeFactors, (p:ℝ)^(f.factorization p) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero Y)
    have hh := congrArg Real.log heq
    rw [Real.log_prod (fun p hp => pow_ne_zero _
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at hh
    simpa only [Real.log_pow] using hh.symm
  have hsum : (Y:ℝ)*(∑ p∈P, Real.log p / p) ≤ (Y:ℝ)*(2*Real.log Y) := calc
    _ = ∑ p∈P, (Y:ℝ)*(Real.log p / p) := mul_sum ..
    _ ≤ ∑ p∈P, 2*(f.factorization p : ℝ)*Real.log p := sum_le_sum one_prime
    _ = 2*∑ p∈P, (f.factorization p : ℝ)*Real.log p := by simp only [mul_sum,mul_assoc]
    _ ≤ 2*∑ p∈f.primeFactors, (f.factorization p : ℝ)*Real.log p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hf (fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = 2*Real.log f := by rw [sum_log]
    _ ≤ 2*Real.log ((Y:ℝ)^Y) := mul_le_mul_of_nonneg_left
      (Real.log_le_log f_pos (by exact_mod_cast Nat.factorial_le_pow Y)) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring
  exact le_of_mul_le_mul_left hsum (by positivity)


private theorem hit_scaled {X p d : ℕ} (hp : p.Prime) (hX : 2≤X) (hd : 2≤d)
    (hcut : p^d≤X) (hlarge : 16*(d-1)≤p) (i : ℕ) :
    ((hit X p i).card : ℝ)*Real.log X ≤
      (64:ℝ)*(d+1)*X/(15*2^d)*(Real.log p/p) := by
  let s := Nat.log p X - 1
  let Q := p^(s+1)
  let b := (p+1)/2
  let q : ℝ := (b:ℝ)/p
  have hdlog := Nat.le_log_of_pow_le hp.one_lt hcut
  have hs : s+1=Nat.log p X := by dsimp [s]; omega
  have hds : d-1≤s := by dsimp [s]; omega
  have hQ : Q≤X := by dsimp [Q]; rw [hs]; exact Nat.pow_log_le_self _ (by omega)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hlogp : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hlogX : 0≤Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1≤X))
  have hlog : Real.log X ≤ ((s:ℝ)+2)*Real.log p := by
    have hpow : X<p^(s+2) := by
      rw [show s+2=Nat.log p X+1 by omega]
      exact Nat.lt_pow_succ_log_self hp.one_lt X
    have h1 := Real.log_le_log (show (0:ℝ)<X by positivity)
      (show (X:ℝ)≤(p:ℝ)^(s+2) by exact_mod_cast hpow.le)
    simpa [Real.log_pow] using h1
  have hquant : ((X/Q+1 : ℕ):ℝ) ≤ 2*(X:ℝ)/(p:ℝ)^(s+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have ht : (X/Q+1)*Q≤2*X := by
      rw [Nat.add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) hQ
    exact_mod_cast ht
  have hcard : ((hit X p i).card : ℝ) ≤ (2*(X:ℝ)/p)*q^s := by
    calc
      _ ≤ (b:ℝ)^s * ((X/Q+1 : ℕ):ℝ) := by exact_mod_cast hit_card hp s i
      _ ≤ (b:ℝ)^s * (2*(X:ℝ)/(p:ℝ)^(s+1)) :=
        mul_le_mul_of_nonneg_left hquant (by positivity)
      _ = _ := by dsimp [q]; rw [div_pow,pow_succ]; field_simp
  obtain ⟨hq,hq'⟩ := rho_bounds hp.two_le
  have hweight : ((s:ℝ)+2)*q^s ≤ ((d:ℝ)+1)*((16/15)/(2:ℝ)^(d-1)) := by
    have he : ((d-1 : ℕ):ℝ)+2=(d:ℝ)+1 := by rw [Nat.cast_sub (by omega)]; ring
    calc
      _ ≤ ((d-1 : ℕ)+2:ℝ)*q^(d-1) := by
        exact discounted_digits hq hq' hds
      _ = ((d:ℝ)+1)*q^(d-1) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rho_power hp.two_le hlarge) (by positivity)
  calc
    _ ≤ ((2*(X:ℝ)/p)*q^s)*Real.log X := mul_le_mul_of_nonneg_right hcard hlogX
    _ ≤ ((2*(X:ℝ)/p)*q^s)*(((s:ℝ)+2)*Real.log p) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ((2*(X:ℝ)/p)*Real.log p)*(((s:ℝ)+2)*q^s) := by ring
    _ ≤ ((2*(X:ℝ)/p)*Real.log p)*(((d:ℝ)+1)*((16/15)/(2:ℝ)^(d-1))) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by
      have hpow : (2:ℝ)^d=(2:ℝ)^(d-1)*2 := by
        conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
      rw [hpow]
      field_simp
      ring


private def candidatePrimes (X P Y d : ℕ) : Finset ℕ :=
  (Icc (P+1) Y).filter fun p => p.Prime ∧ p^d≤X

private def simpleFailures (X w P Y d : ℕ) : Finset ℕ :=
  (range w).biUnion fun i => (candidatePrimes X P Y d).biUnion (fun p => hit X p i)

/-- The contribution of the simple prime divisors above the fixed threshold.
The coefficient is uniform in the length of the window. -/
private theorem simpleFailures_card {X w P Y d : ℕ} (hX : 2≤X) (hY : 2≤Y)
    (hd : 2≤d) (hP : 16*(d-1)≤P) (hcut : Y^d≤X) :
    (15*d*2^d)*(simpleFailures X w P Y d).card ≤ 128*w*(d+1)*X := by
  let S := candidatePrimes X P Y d
  let C : ℝ := (64:ℝ)*(d+1)*X/(15*2^d)
  let U := fun i => S.biUnion fun p => hit X p i
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hbudget := prime_log_budget hY S (fun p hp =>
    ⟨(mem_filter.mp hp).2.1,(mem_Icc.mp (mem_filter.mp hp).1).2⟩)
  have hlY : (d:ℝ)*Real.log Y ≤ Real.log X := by
    have h := Real.log_le_log (show 0<(Y:ℝ)^d by positivity)
      (show (Y:ℝ)^d≤X by exact_mod_cast hcut)
    simpa only [Real.log_pow] using h
  have oneOffset (i : ℕ) : ((U i).card : ℝ)*Real.log X ≤ C*(2*Real.log Y) := by
    have hU : ((U i).card : ℝ) ≤ ∑ p∈S, ((hit X p i).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=S) (t:=fun p => hit X p i))
    calc
      _ ≤ (∑ p∈S, ((hit X p i).card : ℝ))*Real.log X :=
        mul_le_mul_of_nonneg_right hU hlog.le
      _ = ∑ p∈S, ((hit X p i).card : ℝ)*Real.log X := sum_mul ..
      _ ≤ ∑ p∈S, C*(Real.log p/p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpP,hprime,hpX⟩ := mem_filter.mp hp
        exact hit_scaled hprime hX hd hpX (hP.trans (by have := (mem_Icc.mp hpP).1; omega)) i
      _ = C*(∑ p∈S, Real.log p/p) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by dsimp [C]; positivity)
  have hU : ((simpleFailures X w P Y d).card : ℝ) ≤ ∑ i∈range w, ((U i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=range w) (t:=U))
  have hsum : ((simpleFailures X w P Y d).card : ℝ)*Real.log X ≤
      (w:ℝ)*(C*(2*Real.log Y)) := calc
    _ ≤ (∑ i∈range w, ((U i).card : ℝ))*Real.log X :=
      mul_le_mul_of_nonneg_right hU hlog.le
    _ = ∑ i∈range w, ((U i).card : ℝ)*Real.log X := sum_mul ..
    _ ≤ ∑ _i∈range w, C*(2*Real.log Y) := sum_le_sum (fun i _ => oneOffset i)
    _ = _ := by simp
  have hs : ((d:ℝ)*(simpleFailures X w P Y d).card)*Real.log X ≤
      ((w:ℝ)*C*2)*Real.log X := calc
    _ = (d:ℝ)*((simpleFailures X w P Y d).card*Real.log X) := by ring
    _ ≤ (d:ℝ)*((w:ℝ)*(C*(2*Real.log Y))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((w:ℝ)*C*2)*((d:ℝ)*Real.log Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlY (by dsimp [C]; positivity)
  have hfinal := le_of_mul_le_mul_right hs hlog
  have hdiv : (d:ℝ)*(simpleFailures X w P Y d).card ≤
      ((128:ℝ)*w*(d+1)*X)/(15*2^d) := hfinal.trans_eq (by dsimp [C]; ring)
  have h := (le_div_iff₀ (by positivity : 0<(15:ℝ)*2^d)).mp hdiv
  exact_mod_cast (calc
    ((15:ℝ)*d*2^d)*(simpleFailures X w P Y d).card =
        ((d:ℝ)*(simpleFailures X w P Y d).card)*((15:ℝ)*2^d) := by ring
    _ ≤ _ := h)


/-- The exceptional set for a moving cutoff p^d ≤ X, also including all
repeated-prime failures. The bound is exponential in d for fixed w. -/
theorem movingCutoff_cover (w d lam X : ℕ) (hw : 0<w) (hd : 2≤d) (hlam : w≤2^lam)
    (hX : (2^(d+lam+2))^(4*(4*d+3*lam+w+10)) ≤ X) :
    ∃ bad : Finset ℕ, (15*d*2^(d+3))*bad.card ≤ (1024*w*(d+1)+75*d)*X ∧
      ∀ n<X, w≤n → ∀ p : ℕ, p.Prime →
      n.centralBinom.factorization p<(n.descFactorial w).factorization p →
      (p^d≤X ∨ 2≤(n.descFactorial w).factorization p) → n∈bad := by
  classical
  let P : ℕ := 2^(d+lam+2)
  let Y := Nat.findGreatest (fun y : ℕ => y^d≤X) X
  have hP2 : 2≤P := by
    exact (show (2:ℕ)=2^1 by decide).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2d : 2^d≤X := calc
    _ ≤ P^d := Nat.pow_le_pow_left hP2 _
    _ ≤ P^(4*(4*d+3*lam+w+10)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ X := hX
  have hX2 : 2≤X := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by omega : 1≤d)).trans h2d
  have hY2 : 2≤Y := Nat.le_findGreatest hX2 h2d
  have hY : Y^d≤X := Nat.findGreatest_spec (P := fun y : ℕ => y^d≤X) hX2 h2d
  have hP : 16*(d-1)≤P := by
    have h2 := (Nat.lt_two_pow_self : d-2<2^(d-2))
    have hle : d-1≤2^(d-2) := by omega
    apply (Nat.mul_le_mul_left 16 hle).trans
    dsimp [P]
    rw [show (16:ℕ)=2^4 by decide, ←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpw : w<P := hlam.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨E,hE,hcov⟩ := deficient_windows w d lam X hw hlam hX
  let L := simpleFailures X w P Y d
  have hL := simpleFailures_card (w:=w) hX2 hY2 hd hP hY
  have hEs : (15*d*2^(d+3))*E.card≤75*d*X := calc
    _ = (15*d)*(2^(d+3)*E.card) := by ring
    _ ≤ (15*d)*(5*X) := Nat.mul_le_mul_left _ hE
    _ = _ := by ring
  have hLs : (15*d*2^(d+3))*L.card≤1024*w*(d+1)*X := calc
    _ = 8*((15*d*2^d)*L.card) := by rw [pow_add]; norm_num; ring
    _ ≤ 8*(128*w*(d+1)*X) := Nat.mul_le_mul_left _ hL
    _ = _ := by ring
  refine ⟨E ∪ L, ?_, ?_⟩
  · calc
      _ ≤ (15*d*2^(d+3))*(E.card+L.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = (15*d*2^(d+3))*E.card+(15*d*2^(d+3))*L.card := Nat.mul_add ..
      _ ≤ (75*d*X)+(1024*w*(d+1)*X) := Nat.add_le_add hEs hLs
      _ = _ := by ring
  · intro n hn hwN p hp hdv hcase
    by_cases h : p≤P ∨ 2≤(n.descFactorial w).factorization p
    · exact mem_union_left _ (hcov n hn hwN p hp hdv h)
    have hpP : P<p := lt_of_not_ge (fun hh => h (.inl hh))
    have hcut : p^d≤X := hcase.resolve_right (fun hh => h (.inr hh))
    have hval : (n.descFactorial w).factorization p<2 := lt_of_not_ge (fun hh => h (.inr hh))
    have hb : n.centralBinom.factorization p=0 := by omega
    have hitOffset : ∃ i∈range w, p ∣ n-i := by
      by_contra! hnone
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun j hj =>
        Nat.sub_ne_zero_of_lt ((mem_range.mp hj).trans_le hwN)),
        sum_eq_zero (fun j hj => Nat.factorization_eq_zero_of_not_dvd (hnone j hj))] at hdv
      omega
    obtain ⟨i,hi,hdiv⟩ := hitOffset
    have hpi : i<p := (mem_range.mp hi).trans (hpw.trans hpP)
    have hmod : n%p=i := by
      obtain ⟨k,hk⟩ := hdiv
      have heq : n=i+p*k := by have := mem_range.mp hi; omega
      rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hpi]
    have hpX : p≤X := by
      calc
        p = p^1 := (pow_one _).symm
        _ ≤ p^d := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ X := hcut
    have hpY : p≤Y := Nat.le_findGreatest hpX hcut
    have hpS : p∈candidatePrimes X P Y d := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hpY⟩,hp,hcut⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p,hpS,
      mem_filter.mpr ⟨mem_range.mpr hn,hmod,hb⟩⟩⟩)

private theorem budget_constant (d : ℕ) (hd : 12≤d) :
    2*(1024*18*(d+1)+75*d) ≤ 15*2^(d+3) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show d+1+3=d+3+1 by omega,pow_succ]
    omega

/-- Width 18 meets the density budget as soon as d ≥ 12. -/
theorem width18_budget (d : ℕ) (hd : 12≤d) : (by
    classical
    exact ∃ L : ℕ, ∀ X≥L,
      (2*d)*((range X).filter (fun n => 18≤n ∧
        ∃ p : ℕ, p.Prime ∧ p^d≤X ∧
          n.centralBinom.factorization p<(n.descFactorial 18).factorization p)).card ≤ X) := by
  classical
  refine ⟨(2^(d+5+2))^(4*(4*d+3*5+18+10)), ?_⟩
  intro X hX
  obtain ⟨B,hB,hcov⟩ := movingCutoff_cover 18 d 5 X (by decide) (by omega) (by decide) hX
  let bad := (range X).filter (fun n => 18≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤X ∧
    n.centralBinom.factorization p<(n.descFactorial 18).factorization p)
  have hcard : bad.card≤B.card := by
    apply card_le_card
    intro n hn
    obtain ⟨hnX,hn18,p,hp,hpX,hdef⟩ := mem_filter.mp hn
    exact hcov n (mem_range.mp hnX) hn18 p hp hdef (.inl hpX)
  let S := 15*d*2^(d+3)
  have hs : 0<S := by dsimp [S]; positivity
  have h : S*((2*d)*bad.card) ≤ S*X := by
    calc
      S*((2*d)*bad.card) ≤ S*((2*d)*B.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ = (2*d)*(S*B.card) := by ring
      _ ≤ (2*d)*((1024*18*(d+1)+75*d)*X) := Nat.mul_le_mul_left _ hB
      _ = d*(2*(1024*18*(d+1)+75*d))*X := by ring
      _ ≤ d*(15*2^(d+3))*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (budget_constant d hd))
      _ = _ := by dsimp [S]; ring
  exact Nat.le_of_mul_le_mul_left h hs

end Erdos396MovingCutoff
