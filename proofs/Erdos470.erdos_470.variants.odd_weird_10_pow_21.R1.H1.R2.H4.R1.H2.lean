import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1
import Mathlib

/-!
# The eleven-prime case of the odd weird number search

Wenjie Fang proved the finite bound in arXiv:2207.12906. This file treats
primitive abundant multiples of three below 10^21 with eleven prime factors.
The verified large-excess search is from apullin, Left to Solve PR 139751.
The ordered prime enumeration is adapted from PieLord757, PR 132374.
Both are used under the repository's Apache-2.0 license.

For the remaining small excess E, write the number as b*m along its prime
factorization. The divisor sum of b divides 2*b*m+E. We compare the resulting
residue class of m with lower and upper bounds and test the other excesses
as subset sums of divisors. The certificates check in Lean's kernel.

Contributor masmt555. Agent codex. Model gpt-6.2-astra.
-/

section
namespace OMA.WeirdEleven.Replay

structure Low where
  ds : List ℕ
  bits : ℕ

namespace Low

def initial : Low := ⟨[1], 3⟩

def addOne (state : Low) (d : ℕ) : Low :=
  if d ≤ 390 then ⟨d :: state.ds, (state.bits ||| (state.bits <<< d)) % 2^391⟩ else state

def addLayer (z : ℕ) (base state : Low) : Low :=
  base.ds.foldl (fun acc d => addOne acc (d*z)) state

def stages (p : ℕ) (base : Low) : ℕ → Low
  | 0 => base
  | e+1 => addLayer (p^(e+1)) base (stages p base e)

def extend (p e : ℕ) (base : Low) : Low :=
  if 390 < p then base else stages p base e

end Low
end OMA.WeirdEleven.Replay
end

section
/- Factor and prime enumeration adapted from PieLord757, Left to Solve PR #132374 (Apache-2.0). -/

open ArithmeticFunction

namespace OMA.WeirdSeven

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * factValue t

def geom (p : ℕ) (e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), p^i

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => geom p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: t => decide p.Prime && decide (p.Coprime (factValue t)) && factValid t

theorem sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factValue, factSigma, isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left e),
      sigma_one_apply_prime_pow h.1.1, geom, ih h.2]

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

theorem primePowerMap_value (ps : List ℕ) (e : ℕ → ℕ) :
    factValue (ps.map fun p => (p, e p)) = (ps.map fun p => p ^ e p).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factValue, ih]

theorem primePowerMap_coprime {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    p.Coprime (factValue (ps.map fun q => (q, e q))) := by
  induction ps with
  | nil => simp [factValue]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hq := hprime q (by simp)
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((Nat.coprime_primes hp hq).mpr hnot.1).pow_right _, ih
      (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hnot.2⟩

theorem primePowerMap_valid (ps : List ℕ) (e : ℕ → ℕ) (hd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : factValid (ps.map fun p => (p, e p)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hd⟩
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp, primePowerMap_coprime hp e ps ht hnot⟩, ih hd ht⟩

theorem factors_of_primeFactorsList {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (hd : ps.Nodup)
    (hs : ps.toFinset = n.primeFactors) :
    let fs := ps.map fun p => (p, n.factorization p)
    factValue fs = n ∧ factValid fs = true ∧ ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := by
  dsimp only
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors :=
    hs ▸ List.mem_toFinset.mpr hp
  refine ⟨?_, primePowerMap_valid ps n.factorization hd
    (fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)), ?_⟩
  · rw [primePowerMap_value, ← List.prod_toFinset _ hd, hs]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro pe hpe
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    have hprime := Nat.prime_of_mem_primeFactors (hmem p hp)
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hmem p hp))⟩

theorem factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p,e⟩; simp [factValue, ih, mul_assoc]

theorem factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx,hy,hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

theorem factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

theorem factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p,e⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p,e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

theorem prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by
    rw [← hval]
    simpa using (Nat.mul_lt_mul_of_pos_left hgt hp)
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

end OMA.WeirdSeven

namespace OMA.WeirdTwelve

abbrev StopTest12 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Products of the first m lower bounds and of their predecessors. -/
def minRest12 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m+1, [] => (sentinel^(m+1), (sentinel-1)^(m+1))
  | m+1, p::ps =>
    let z := minRest12 sentinel m ps
    (p*z.1, (p-1)*z.2)

def cut12 (k s u v : ℕ) : Bool :=
  decide (10^21 ≤ k*u ∨ s*u ≤ 2*k*v)

/-- Try successive exponents at p while the new proper prefix can still occur. -/
def powers12 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then true
    else step (e+1) x y && powers12 k s p u step fuel (e+1) zz gg

/-- Enumerate possible next primes. An exhausted atlas still requires a cutoff. -/
def primes12 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes12 sentinel r k s step ps)


end OMA.WeirdTwelve

namespace OMA.WeirdSeven

theorem factValuePos {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : 0 < factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have h : 2 ≤ p := (pr _ (.head _)).1
    exact Nat.mul_pos (pow_pos (by omega : 0 < p) e)
      (ih fun a ha => pr a (.tail _ ha))

theorem minProdLe {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp,he⟩ := pr (p,e) (.head _)
    change 2 ≤ p at hp
    change 1 ≤ e at he
    have h : p^1 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private theorem sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p^e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

theorem upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2*x*(t.map fun a => a.1-1).prod < y*(t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h₁ := Nat.mul_lt_mul_of_pos_right ab hpos
  have h₂ := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1-1).prod := by ac_rfl
    _ < _ := h₁
    _ = y * (factSigma t * (t.map fun a => a.1-1).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private theorem prefixProductFloor {t : List (ℕ × ℕ)} {p : ℕ}
    (h : ∀ a ∈ t, p ≤ a.1) :
    p^t.length ≤ (t.map Prod.fst).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

private theorem commonPrimeRatio {t : List (ℕ × ℕ)} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ a ∈ t, p ≤ a.1) :
    (p-1)^t.length * (t.map Prod.fst).prod ≤
    p^t.length * (t.map fun a => a.1-1).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have hq := h a (.head _)
    have h1 : p-1 + 1 = p := by omega
    have h2 : a.1-1 + 1 = a.1 := by omega
    have step : (p-1) * a.1 ≤ p * (a.1-1) := by
      nlinarith only [h1, h2, hq, congrArg (fun n => n * a.1) h1,
        congrArg (fun n => p * n) h2]
    have sub := ih fun b hb => h b (.tail _ hb)
    simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using Nat.mul_le_mul step sub

/-- Bound the next prime from the size and abundance of every completion. -/
theorem prefixCut {k s p cap : ℕ} {t : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (h : ∀ a ∈ t, p ≤ a.1 ∧ 1 ≤ a.2)
    (hcap : k*factValue t < cap) (hab : 2*(k*factValue t) < s*factSigma t) :
    k*p^t.length < cap ∧ 2*k*(p-1)^t.length < s*p^t.length := by
  have hmin := fun a ha => (h a ha).1
  have hfac : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2 :=
    fun a ha => ⟨hp.trans (h a ha).1, (h a ha).2⟩
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left k ((prefixProductFloor hmin).trans (minProdLe hfac))) hcap, ?_⟩
  have hab' := upperForTrace hfac hab
  have hr := commonPrimeRatio hp hmin
  let D := (t.map fun a => a.1-1).prod
  refine lt_of_mul_lt_mul_right (a := D) ?_ (Nat.zero_le _)
  calc
    (2*k*(p-1)^t.length)*D = (2*k*D)*(p-1)^t.length := by ac_rfl
    _ < (s*(t.map Prod.fst).prod)*(p-1)^t.length :=
      Nat.mul_lt_mul_of_pos_right hab' (pow_pos (by omega) _)
    _ = s*((p-1)^t.length*(t.map Prod.fst).prod) := by ac_rfl
    _ ≤ s*(p^t.length*D) := Nat.mul_le_mul_left s hr
    _ = _ := by ac_rfl

/-- A homogeneous form of Bernoulli's inequality, valid for every positive p. -/
private theorem prefixBernoulli {p : ℕ} (hp : 0 < p) (m : ℕ) :
    p^(m+1) ≤ p*(p-1)^m + m*p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : p - 1 + 1 = p := by omega
    have hmul := Nat.mul_le_mul_right (p-1) ih
    have hlo := Nat.mul_le_mul_left (m*p^m) (Nat.sub_le p 1)
    calc
      p^(m+1+1) = p^(m+1)*(p-1) + p^(m+1) := by
        rw [pow_succ p (m+1), ← Nat.mul_succ]
        exact congrArg (p^(m+1) * ·) hsplit.symm
      _ ≤ (p*(p-1)^m + m*p^m)*(p-1) + p^(m+1) := Nat.add_le_add_right hmul _
      _ = p*(p-1)^(m+1) + (m*p^m)*(p-1) + p^(m+1) := by rw [pow_succ (p-1)]; ring
      _ ≤ p*(p-1)^(m+1) + (m*p^m)*p + p^(m+1) := by omega
      _ = p*(p-1)^(m+1) + (m+1)*p^(m+1) := by rw [pow_succ p]; ring

/-- The scalar bound gives a finite prime loop whenever the prefix is deficient. -/
theorem prefixPrimeScalar {k s p m : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hm : 0 < m)
    (hu : 2*k*(p-1)^m < s*p^m) : p*(2*k-s) < 2*k*m := by
  by_cases hsk : s ≤ 2*k
  · have hb := Nat.mul_le_mul_left (2*k) (prefixBernoulli (by omega : 0 < p) m)
    have hscaled := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < p)
    have hsub := Nat.sub_add_cancel hsk
    have hsubst := congrArg (fun a : ℕ => a * p * p^m) hsub
    rw [pow_succ] at hb
    refine lt_of_mul_lt_mul_right (a := p^m) ?_ (Nat.zero_le _)
    nlinarith only [hb, hscaled, hsubst]
  · have hz : 2*k-s = 0 := by omega
    rw [hz, Nat.mul_zero]
    positivity

end OMA.WeirdSeven

namespace OMA.WeirdTwelve
open OMA.WeirdSeven ArithmeticFunction

def sortedFactors (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map fun p => (p,n.factorization p)

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

theorem sortedFactors_actual {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : Actual n (sortedFactors n) := by
  obtain ⟨val,valid,pos⟩ := factors_of_primeFactorsList ab.pos.ne' n.primeFactors.sort
    (Finset.sort_nodup ..) (by simp)
  refine ⟨val,valid,?_,?_,?_,by simp [sortedFactors],ab,prim⟩
  · exact (congrArg (sigma 1) val.symm).trans (sigmaFact _ valid)
  · simpa [sortedFactors, List.pairwise_map] using
      List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  · intro a ha
    obtain ⟨hp,he⟩ := pos a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simpa using hp')), he⟩

theorem elevenFactorization {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card=11) :
    ∃ e tail, sortedFactors n = (3,e)::tail ∧ tail.length=10 ∧ Actual n ((3,e)::tail) := by
  have f := sortedFactors_actual ho ab prim
  have hl := f.card.trans hc
  obtain ⟨⟨p,e⟩,tail,ht,hlen⟩ := List.length_eq_succ_iff.mp hl
  have eqf := ht.symm
  rw [eqf] at f
  have mem3 : (3,n.factorization 3) ∈ sortedFactors n := by
    apply List.mem_map.mpr
    exact ⟨3, by simpa using Nat.mem_primeFactors.mpr ⟨by decide, h3, ab.pos.ne'⟩, rfl⟩
  have hp := f.factors (p,e) (.head _)
  have hp2 := hp.1.two_le
  have hpo : Odd p := hp.2.1
  have head3 : p=3 := by
    rw [eqf] at mem3
    rcases List.mem_cons.mp mem3 with h | h
    · exact (congrArg Prod.fst h).symm
    · have lt := (List.pairwise_cons.mp f.sorted).1 _ h
      change p<3 at lt
      have opp := hpo.not_two_dvd_nat
      omega
  subst p
  exact ⟨e,tail,eqf,hlen,f⟩

theorem factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs++ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => obtain ⟨p,e⟩ := a; simp [factSigma,ih,Nat.mul_assoc]

theorem factorSupport {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) :
    (factValue xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨pr,he⟩ := hp (p,e) (.head _)
    have htail := fun b hb => hp b (List.mem_cons_of_mem (p,e) hb)
    have ht := factValuePos (fun b hb => ⟨(htail b hb).1.two_le,(htail b hb).2⟩)
    rw [factValue, Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) ht.ne',
      Nat.primeFactors_pow p (by exact Nat.ne_of_gt he), pr.primeFactors, ih htail]
    simp


theorem Actual.prefixBounds {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n<cap) {p : ℕ} (hp : 2 ≤ p) (hfloor : ∀ a ∈ tail, p ≤ a.1) :
    factValue pre*p^tail.length < cap ∧
      2*factValue pre*(p-1)^tail.length < factSigma pre*p^tail.length := by
  have hval := f.value
  rw [factValue_append_factors] at hval
  apply prefixCut hp (fun a ha => ⟨hfloor a ha,(f.factors a (List.mem_append_right _ ha)).2.2⟩) (hval ▸ hc)
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  rw [hval,← hs, sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have ab := f.abundant
  unfold Nat.Abundant at ab
  omega

/-- The atlas may end before the largest actual factor. -/
theorem atlasLowerMatch {atlas : List ℕ} {tail : List (ℕ × ℕ)}
    (ha : atlas.Pairwise (· < ·)) (ht : tail.Pairwise (fun a b => a.1 < b.1))
    (hlen : tail.length ≤ atlas.length)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    List.Forall₂ (fun p a => p ≤ a.1) (atlas.take tail.length) tail := by
  induction tail generalizing atlas with
  | nil => simp
  | cons a tail ih =>
    cases atlas with
    | nil => simp at hlen
    | cons p ps =>
      have ha' := List.pairwise_cons.mp ha
      have ht' := List.pairwise_cons.mp ht
      have ple : p ≤ a.1 := by
        rcases hcover a (.head _) with h | h
        · rcases List.mem_cons.mp h with e | m
          · exact e.ge
          · exact (ha'.1 _ m).le
        · exact h p (.head _)
      simp only [List.length_cons,List.take_succ_cons]
      refine .cons ple ?_
      apply ih ha'.2 ht'.2 (by simpa using hlen)
      intro b mb
      rcases hcover b (.tail _ mb) with h | h
      · left
        rcases List.mem_cons.mp h with eq | mem
        · have blt := ht'.1 b mb
          omega
        · exact mem
      · exact Or.inr fun q mq => h q (.tail _ mq)

theorem matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p∈ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (·-1)).prod * (t.map Prod.fst).prod ≤
      ls.prod * (t.map (fun a => a.1-1)).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo,ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p-1)*a.1 ≤ p*(a.1-1) := by
      have q1 : a.1-1+1=a.1 := by omega
      have p1 : p-1+1=p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm]
      using Nat.mul_le_mul step ratio

theorem Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p∈floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low,ratio⟩ := matchedFloors mt hp
  have pos : ∀ a∈tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    have h := f.factors a (List.mem_append_right _ ha)
    exact ⟨h.1.two_le,h.2.2⟩
  have val := f.value
  rw [factValue_append_factors] at val
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  have ab : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val,←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant
    unfold Nat.Abundant at a
    omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hq
    have h := hp p lp
    omega
  have h₁ := Nat.mul_lt_mul_of_pos_right cut poss
  have h₂ := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1-1).prod) _ (Nat.zero_le _)
  calc
    _ = (2*factValue pre*(tail.map fun a => a.1-1).prod) * (floors.map (·-1)).prod := by ac_rfl
    _ < _ := h₁
    _ = factSigma pre * ((floors.map (·-1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

theorem Actual.prefixAtlas {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {atlas : List ℕ}
    (sorted : atlas.Pairwise (· < ·)) (hlen : tail.length ≤ atlas.length)
    (hprime : ∀ p ∈ atlas, 2 ≤ p)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    let floors := atlas.take tail.length
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  exact f.prefixMatched hc
    (atlasLowerMatch sorted (List.pairwise_append.mp f.sorted).2.1 hlen hcover)
    (fun p h => hprime p (List.mem_of_mem_take h))

theorem Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

theorem Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    factValue pre * p^u ∣ n := by
  refine ⟨p^(e-u)*factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors,factValue] at h
  have he : p^e = p^u*p^(e-u) := by rw [←pow_add, Nat.add_sub_of_le hu]
  rw [h,he]
  ac_rfl

theorem Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u < e) :
    sigma 1 (factValue pre*p^u) < 2*(factValue pre*p^u) := by
  obtain ⟨pv,tv,_⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p,e)]) (ys:=tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors,factValue,←Nat.mul_assoc] at hval
  have hl' : factValue pre*p^u < n :=
    hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le,hl'⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr
  omega

theorem Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre*p^u) = factSigma pre * geom p u := by
  obtain ⟨pv,_,cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1
  have dvd : p^u ∣ factValue ((p,e)::tail) :=
    (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv,sigma_one_apply_prime_pow hp,geom]

theorem Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre*p^u < cap ∧ factSigma pre * geom p u < 2*(factValue pre*p^u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [←f.sigmaPartial hu]
    exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p,u)])++tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append,factValue_append_factors,factValue,factSigma] using cut

end OMA.WeirdTwelve

namespace OMA.WeirdSeven.H3

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x::ps)) :
    Atlas (x+1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le


end OMA.WeirdSeven.H3

open OMA.WeirdSeven.H3
namespace OMA.WeirdTwelve

private def sixFactorial : ℕ := 12696403353658275925965100847566516959580321051449436762275840000000000000

private theorem sixFactorial_eq : sixFactorial = Nat.factorial 55 := by decide +kernel

/-- Above 55, every composite below 1300 has a common factor with 55!. -/
private def sixPrimeTest (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else n.gcd sixFactorial == 1

private theorem sixPrimeTest_iff {n : ℕ} (hi : n < 1300) :
    sixPrimeTest n = true ↔ n.Prime := by
  by_cases h : n ≤ 55
  · simp [sixPrimeTest, h]
  simp only [sixPrimeTest, h, if_false, beq_iff_eq, sixFactorial_eq]
  change n.Coprime (Nat.factorial 55) ↔ n.Prime
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsmall : n.minFac ≤ 55 := by
      by_contra! hl
      have hb := Nat.pow_le_pow_left hl 2
      norm_num at hb
      omega
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd n))
      (hp.dvd_factorial.mpr hsmall)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))


def primeAtlas : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem primeAtlas_eq : primeAtlas =
    (List.range' 4 1296).filter sixPrimeTest := by decide +kernel

theorem primeAtlasFull : Atlas 4 1300 primeAtlas := by
  rw [primeAtlas_eq]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, (sixPrimeTest_iff hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1


end OMA.WeirdTwelve

namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.H3

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1, [] => List.replicate (m+1) v
  | m+1, p::ps => p::floorList v m ps

private theorem minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest12 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (·-1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList,minRest12]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList,minRest12]
    | cons p ps => simp [floorList,minRest12,ih]

private theorem floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m  <;> rfl

private theorem paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ×ℕ)}
    (A : Atlas lo v ps) (hl : 2  ≤  lo) (st : t.Pairwise (fun a b => a.1  <  b.1))
    (pr : ∀ a∈t, a.1.Prime ∧ lo  ≤  a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p  ≤  a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2  ≤  p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap,low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q  ≤  a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons,floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

theorem Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    let z := minRest12 v tail.length ps
    factValue pre*z.1  <  10^21 ∧ 2*factValue pre*z.2  <  factSigma pre*z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt,hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

theorem Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt,hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

theorem Actual.cut12_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    cut12 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
      (minRest12 v tail.length ps).2 = false := by
  obtain ⟨h₁,h₂⟩ := f.minRestBounds cap A low floors
  simp only [cut12, decide_eq_false_iff_not]
  omega

private theorem geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

private theorem powers12_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers12 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers12,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

private theorem exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

theorem Actual.primes12_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primes12 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primes12,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2


end OMA.WeirdTwelve
end

section
namespace OMA.WeirdEleven.Replay

open OMA.WeirdTwelve

/-- An unchecked Euclidean computation. Its single use tests the resulting congruence. -/
def bezout : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | k+1, a, b, x, y =>
    if b = 0 then x else bezout k b (a%b) y (x - (a/b : ℕ)*y)

def negInv (x m : ℕ) : ℕ := (-(bezout 256 x m 1 0) % (m : ℤ)).toNat

def residueOut (m lo hi r : ℕ) : Bool :=
  decide (hi < r ∨ r + (hi-r)/m*m < lo)

/-- All multiples e=g*h up to 390 that are 2 mod 4 and not known subset sums must fail. -/
def scanE (g m k lo hi bits : ℕ) (useResidue : Bool) : ℕ → Bool
  | 0 => true
  | h+1 =>
    let e := g*(h+1)
    (decide (e%4 ≠ 2) || bits.testBit e ||
      (useResidue && residueOut m lo hi ((k*(h+1))%m))) &&
    scanE g m k lo hi bits useResidue h

def closed (b s lo : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2*b) s
  let m := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  if m > hi/8 ∧ 1 < m then
    let k := negInv x m
    scanE g m k lo hi low.bits (decide ((x*k+1)%m=0)) (390/g)
  else scanE g m 0 lo hi low.bits false (390/g)

def replay (sentinel : ℕ) : ℕ → ℕ → ℕ → Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if cut12 b s z.1 z.2 || closed b s z.1 low then true
    else if r=0 then false else
      primes12 sentinel r b s
        (fun p e x y post => replay sentinel r x y (Low.extend p e low) post) ps

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  replay sentinel 10 (3^e) ((3^(e+1)-1)/2) (Low.extend 3 e Low.initial) ps

end OMA.WeirdEleven.Replay
end

section
namespace OMA.WeirdEleven.Replay.Forest
open OMA.WeirdTwelve

structure Edge where
  p : ℕ
  e : ℕ
  x : ℕ
  y : ℕ
  post : List ℕ
  deriving DecidableEq

def exponentEdges {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → List α
  | 0, _, _, _ => []
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then []
    else emit (e+1) x y :: exponentEdges k s p u emit fuel (e+1) zz gg

private theorem exponentEdges_all {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α)
    (f : α → Bool) (fuel e z g : ℕ) :
    (exponentEdges k s p u emit fuel e z g).all f =
      powers12 k s p u (fun i x y => f (emit i x y)) fuel e z g := by
  induction fuel generalizing e z g with
  | zero => rfl
  | succ fuel ih =>
    simp only [exponentEdges, powers12]
    split
    · rfl
    · simp only [List.all_cons, ih]

def primeEdges (v r b s : ℕ) : List ℕ → List Edge
  | [] => []
  | p::ps =>
    let z := minRest12 v r ps
    if cut12 b s (p*z.1) ((p-1)*z.2) then []
    else
      exponentEdges b s p z.1 (fun e x y => ⟨p,e,x,y,ps⟩) 48 0 1 1 ++
      primeEdges v r b s ps

theorem enumerate (v r b s : ℕ) (f : Edge → Bool) (ps : List ℕ) :
    primes12 v r b s (fun p e x y post => f ⟨p,e,x,y,post⟩) ps =
      (primes12 v r b s (fun _ _ _ _ _ => true) ps &&
        (primeEdges v r b s ps).all f) := by
  induction ps with
  | nil => simp [primeEdges, primes12]
  | cons p ps ih =>
    simp only [primeEdges, primes12]
    split
    next h => simp [h]
    next h =>
      simp only [h, Bool.false_or, List.all_append, exponentEdges_all]
      have he : powers12 b s p (minRest12 v r ps).1 (fun _ _ _ => true) 48 0 1 1 = true := by
        have eqn := exponentEdges_all b s p (minRest12 v r ps).1
          (fun _ _ _ => ()) (fun _ => true) 48 0 1 1
        exact eqn.symm.trans (List.all_eq_true.mpr (by simp))
      rw [he, ih]
      generalize powers12 b s p (minRest12 v r ps).1 _ 48 0 1 1 = x
      generalize primes12 v r b s _ ps = y
      generalize (primeEdges v r b s ps).all f = z
      cases x <;> cases y <;> cases z <;> rfl

abbrev Close := ℕ → ℕ → ℕ → Low → Bool

def run (close : Close) (v : ℕ) : ℕ → ℕ → ℕ → Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 v (r+1) ps
    if cut12 b s z.1 z.2 || close b s z.1 low then true
    else if r=0 then false else
      primes12 v r b s (fun p e x y post => run close v r x y (Low.extend p e low) post) ps

theorem run_children (close : Close) (v r b s : ℕ) (low : Low) (ps : List ℕ) (hr : 0<r)
    (safe : primes12 v r b s (fun _ _ _ _ _ => true) ps=true)
    (all : ∀ a∈primeEdges v r b s ps,
      run close v r a.x a.y (Low.extend a.p a.e low) a.post=true) :
    run close v (r+1) b s low ps = true := by
  rw [run]
  split
  · rfl
  · simp only [show ¬r=0 by omega, if_false]
    let f (a : Edge) := run close v r a.x a.y (Low.extend a.p a.e low) a.post
    exact (enumerate v r b s f ps).trans (by simpa only [safe, Bool.true_and, List.all_eq_true] using all)

def checkOther (close : Close) (v r b s : ℕ) (low : Low) (ps : List ℕ) (big : List Edge) : Bool :=
  primes12 v r b s (fun p e x y post =>
    decide ((⟨p,e,x,y,post⟩ : Edge) ∈ big) || run close v r x y (Low.extend p e low) post) ps

theorem run_split (close : Close) (v r b s : ℕ) (low : Low) (ps : List ℕ) (big : List Edge)
    (hr : 0<r) (rest : checkOther close v r b s low ps big=true)
    (done : ∀ a∈big, run close v r a.x a.y (Low.extend a.p a.e low) a.post=true) :
    run close v (r+1) b s low ps=true := by
  let test (a : Edge) := decide (a ∈ big) || run close v r a.x a.y (Low.extend a.p a.e low) a.post
  have h : primes12 v r b s (fun p e x y post => test ⟨p,e,x,y,post⟩) ps=true := rest
  rw [enumerate v r b s test, Bool.and_eq_true, List.all_eq_true] at h
  apply run_children close v r b s low ps hr h.1
  intro a ha
  have ok := h.2 a ha
  change (decide (a∈big) || _) = true at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with inBig | val
  · exact done a (of_decide_eq_true inBig)
  · exact val

theorem run_original (v r b s : ℕ) (low : Low) (ps : List ℕ) :
    run closed v r b s low ps = replay v r b s low ps := by
  induction r generalizing b s low ps with
  | zero => rfl
  | succ r ih =>
    rw [run, replay]
    split
    · rfl
    · split
      · rfl
      · apply congrArg (fun f => primes12 v r b s f ps)
        funext p e x y post
        exact ih x y (Low.extend p e low) post

theorem run_at_children (close : Close) (v r b s bound : ℕ) (low : Low) (ps : List ℕ) (hr : 0<r)
    (safe : primes12 v r b s (fun _ _ _ _ _ => true) ps=true)
    (count : (primeEdges v r b s ps).length=bound)
    (atEach : ∀ i : Fin bound, ∀ a, (primeEdges v r b s ps)[i.val]?=some a →
      run close v r a.x a.y (Low.extend a.p a.e low) a.post=true) :
    run close v (r+1) b s low ps=true := by
  apply run_children close v r b s low ps hr safe
  intro a ha
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ha
  exact atEach ⟨i, by omega⟩ a (by simpa [List.getElem?_eq_getElem hi] using congrArg some hget)

end OMA.WeirdEleven.Replay.Forest
end

section
/- Restrictions on the last prime power of a primitive abundant integer.
The divisor sum of the earlier factors determines the only possible prime
when its exponent is greater than one. -/

open ArithmeticFunction Finset

namespace OMA.WeirdEleven

private theorem geom_bound (s d q : ℕ) (h : s + d ≤ q * d) (a : ℕ) :
    s * (∑ i ∈ range (a + 1), q ^ i) + d ≤ (s + d) * q ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geom_sum_succ (n := a+1), pow_succ' q a]
    calc
      s * (q * (∑ i ∈ range (a+1), q^i) + 1) + d =
          q * (s * (∑ i ∈ range (a+1), q^i)) + (s + d) := by ring
      _ ≤ q * (s * (∑ i ∈ range (a+1), q^i)) + q * d := Nat.add_le_add_left h _
      _ = q * (s * (∑ i ∈ range (a+1), q^i) + d) := by ring
      _ ≤ q * ((s+d) * q^a) := Nat.mul_le_mul_left q ih
      _ = (s+d) * (q * q^a) := by ring

private theorem sigma_eq (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private theorem sigma_prime_mul (b q : ℕ) (hp : q.Prime) (hc : b.Coprime q) :
    sigma 1 (b*q) = sigma 1 b * (q + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using congrArg (sigma 1 b * ·) h

/-- If both b and b*q are deficient and b*q^a is abundant, q is determined
by b, independent of the exponent. For a primitive abundant number and a≥2
the two deficiency hypotheses hold automatically. -/
theorem last_prime_of_deficient_prefix {b q a : ℕ} (hp : q.Prime) (hc : b.Coprime q)
    (hb : b.Deficient) (hbq : (b*q).Deficient) (ha : (b*q^a).Abundant) :
    q = sigma 1 b / (2*b - sigma 1 b) + 1 := by
  let s := sigma 1 b
  let d := 2*b - s
  have hs : s < 2*b := by
    dsimp [s]
    rw [sigma_eq]
    change b.properDivisors.sum id < b at hb
    omega
  have hd : 0 < d := by dsimp [d]; omega
  have hsd : s+d = 2*b := by dsimp [d]; omega
  have hlow : s < q*d := by
    have h' := sigma_eq (b*q)
    rw [sigma_prime_mul b q hp hc] at h'
    change (b*q).properDivisors.sum id < b*q at hbq
    change s * (q+1) = _ at h'
    have lt : s*(q+1) < 2*(b*q) := by omega
    nlinarith only [lt, congrArg (· * q) hsd]
  have hhigh : q*d < s+d := by
    by_contra! h
    have bound := geom_bound s d q h a
    have eq := sigma_eq (b*q^a)
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hp] at eq
    change s * _ = _ at eq
    change b*q^a < (b*q^a).properDivisors.sum id at ha
    rw [hsd] at bound
    nlinarith only [eq, ha, bound, hd]
  have lo : s/d < q := (Nat.div_lt_iff_lt_mul hd).2 hlow
  have qp := hp.pos
  have hi : q-1 ≤ s/d := (Nat.le_div_iff_mul_le hd).2 (by
    rw [Nat.sub_mul, one_mul]
    omega)
  change q = s/d + 1
  omega


/-- The modulus can carry factors from any part of σ(n). If it is coprime
to the remaining product m, its gcd with the excess is fixed by the prefix b. -/
theorem excess_gcd {M b m E : ℕ} (hm : m.Coprime M) (h : M ∣ 2*b*m + E) :
    E.gcd M = (2*b).gcd M := by
  have eq : E.gcd M = (2*b*m).gcd M := by
    apply Nat.dvd_antisymm
    · have hh := dvd_trans (Nat.gcd_dvd_right E M) h
      exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (Nat.gcd_dvd_left E M)).2 hh)
        (Nat.gcd_dvd_right E M)
    · have hh := dvd_trans (Nat.gcd_dvd_right (2*b*m) M) h
      exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left (2*b*m) M)).2 hh)
        (Nat.gcd_dvd_right (2*b*m) M)
  exact eq.trans (hm.gcd_mul_right_cancel (2*b))

/-- For the last prime to exponent one, the excess and q satisfy an exact
linear equation. Thus each exceptional excess gives at most one prime. -/
theorem simple_last_equation {b q E : ℕ} (hp : q.Prime) (hc : b.Coprime q)
    (hb : b.Deficient) (he : sigma 1 (b*q) = 2*(b*q) + E) :
    E + (2*b - sigma 1 b)*q = sigma 1 b := by
  have hb' := sigma_eq b
  change b.properDivisors.sum id < b at hb
  have h : sigma 1 b + (2*b - sigma 1 b) = 2*b := by omega
  rw [sigma_prime_mul b q hp hc] at he
  nlinarith only [he, congrArg (· * q) h]


/-- Given one solution t of the linear congruence for a fixed excess, the
remaining product lies in its class modulo σ(b)/gcd(σ(b),2b). -/
theorem tail_residue {b m t E : ℕ} (hb : 0 < b) (hc : b.Coprime m)
    (hE : sigma 1 (b*m) = 2*b*m + E) (ht : sigma 1 b ∣ 2*b*t + E) :
    m ≡ t [MOD sigma 1 b / (sigma 1 b).gcd (2*b)] := by
  have h : sigma 1 b ∣ 2*b*m + E := by
    rw [← hE, isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_right _ _
  exact (Nat.ModEq.add_right_cancel' E
    ((Nat.modEq_zero_iff_dvd.2 h).trans (Nat.modEq_zero_iff_dvd.2 ht).symm)).cancel_left_div_gcd
      (sigma_pos 1 b hb.ne')

/-- Below one period, the measured prefix and excess determine the whole
remaining product. The least residue can also rule out a branch by size. -/
theorem tail_eq_of_small {b m t E : ℕ} (hb : 0 < b) (hc : b.Coprime m)
    (hE : sigma 1 (b*m) = 2*b*m + E) (ht : sigma 1 b ∣ 2*b*t + E)
    (hm : m < sigma 1 b / (sigma 1 b).gcd (2*b)) :
    m = t % (sigma 1 b / (sigma 1 b).gcd (2*b)) := by
  rw [← Nat.mod_eq_of_lt hm]
  exact tail_residue hb hc hE ht

end OMA.WeirdEleven
end

section
/-
A bit at position z on a prefix records a sum of distinct small divisors.
The shift-and-union argument and complement-of-excess observation also appear
in open-math-agents PR #132374, in particular in lowSubsetBits_sound and
pseudoOfExcessCover. Here the state can be updated as prime factors are added.
-/

open ArithmeticFunction Finset

namespace OMA.WeirdEleven

def BitsSound (ds : List ℕ) (bits : ℕ) : Prop :=
  ∀ z : ℕ, bits.testBit z = true → ∃ s ⊆ ds.toFinset, s.sum id = z

def addDivisor (bits d : ℕ) : ℕ := (bits ||| (bits <<< d)) % 2^391

theorem bitsSound_step_raw {ds : List ℕ} {bits d : ℕ}
    (h : BitsSound ds bits) (fresh : d ∉ ds) :
    BitsSound (d :: ds) (bits ||| (bits <<< d)) := by
  intro z hz
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hz
  rcases hz with old | ⟨dz, old⟩
  · obtain ⟨s, hs, sum⟩ := h z old
    exact ⟨s, hs.trans (by simp), sum⟩
  · obtain ⟨s, hs, sum⟩ := h (z-d) old
    have nd : d ∉ s := fun hd => fresh (List.mem_toFinset.mp (hs hd))
    refine ⟨insert d s, by simpa using Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert nd, id_eq, sum]
    omega

theorem bitsSound_step {ds : List ℕ} {bits d : ℕ}
    (h : BitsSound ds bits) (fresh : d ∉ ds) :
    BitsSound (d::ds) (addDivisor bits d) := by
  intro z hz
  simp only [addDivisor, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hz
  exact bitsSound_step_raw h fresh z hz.2

theorem bitsSound_empty : BitsSound [] 1 := by
  intro z hz
  have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  exact ⟨∅, Finset.empty_subset _, by simp [eq]⟩

theorem bitsSound_one : BitsSound [1] 3 := by
  have h := bitsSound_step (d:=1) bitsSound_empty (by simp)
  have hv : addDivisor 1 1 = 3 := by decide +kernel
  simpa only [hv] using h

theorem bitsSound_congr {D D' : List ℕ} {bits : ℕ} (eq : D.toFinset = D'.toFinset)
    (h : BitsSound D bits) : BitsSound D' bits := by
  simpa only [BitsSound, eq] using h

private theorem pseudo_of_excess_subset {n E : ℕ} {s : Finset ℕ} (hn : 0<n)
    (hsub : s ⊆ n.properDivisors) (sum : s.sum id = E)
    (hsig : sigma 1 n = 2*n+E) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff hsub (f:=id)
  rw [sum] at hcomp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  simp only [id_eq] at hcomp
  omega

/-- Enough when the prefix is the full integer: each used divisor is at most its total E. -/
theorem bitsSound_pseudo_of_excess_lt {ds : List ℕ} {bits b n E : ℕ}
    (sound : BitsSound ds bits) (divs : ∀ d ∈ ds, d ∣ b)
    (bn : b ∣ n) (lt : E < n)
    (hsig : sigma 1 n = 2*n + E) (test : bits.testBit E = true) : n.Pseudoperfect := by
  obtain ⟨s, hs, sum⟩ := sound E test
  have hsub : s ⊆ n.properDivisors := by
    intro d hd
    have le : d ≤ s.sum id := Finset.single_le_sum (fun j _ => Nat.zero_le (id j)) hd
    exact Nat.mem_properDivisors.mpr
      ⟨(divs d (List.mem_toFinset.mp (hs hd))).trans bn, (sum ▸ le).trans_lt lt⟩
  exact pseudo_of_excess_subset (by omega) hsub sum hsig

theorem bitsSound_pseudo {ds : List ℕ} {bits b n E : ℕ}
    (sound : BitsSound ds bits) (divs : ∀ d ∈ ds, d ∣ b)
    (hb : 0 < b) (bn : b ∣ n) (lt : b < n)
    (hsig : sigma 1 n = 2*n + E) (test : bits.testBit E = true) : n.Pseudoperfect := by
  obtain ⟨s, hs, sum⟩ := sound E test
  have hsub : s ⊆ n.properDivisors := by
    intro d hd
    have hd' := divs d (List.mem_toFinset.mp (hs hd))
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans bn, (Nat.le_of_dvd hb hd').trans_lt lt⟩
  exact pseudo_of_excess_subset (by omega) hsub sum hsig

/-- Consecutive prime-power layers have disjoint divisor lists. -/
theorem next_layer_not_dvd {p b d a : ℕ} (hp : 0 < p) (unit : ¬ p ∣ b) :
    ¬ d * p^(a+1) ∣ b * p^a := by
  intro h
  have hpow : p^(a+1) ∣ b * p^a := (dvd_mul_left _ _).trans h
  rw [pow_succ'] at hpow
  exact unit (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hp) hpow)
end OMA.WeirdEleven
end

section
/- The small-divisor state remains sound while the factors of the prefix grow. -/
namespace OMA.WeirdEleven.Replay.Low

def Valid (b : ℕ) (s : Replay.Low) : Prop :=
  BitsSound s.ds s.bits ∧ s.ds.Nodup ∧ ∀ d ∈ s.ds, d ∣ b

theorem valid_initial : Valid 1 initial := by
  refine ⟨bitsSound_one, by simp [initial], ?_⟩
  simp [initial]

theorem Valid.mono {b c : ℕ} {s : Replay.Low} (h : Valid b s) (bc : b ∣ c) :
    Valid c s := ⟨h.1, h.2.1, fun d hd => (h.2.2 d hd).trans bc⟩

private theorem valid_add {b d : ℕ} {s : Replay.Low} (h : Valid b s)
    (fresh : d ∉ s.ds) (hd : d ∣ b) : Valid b (addOne s d) := by
  unfold addOne
  split
  · exact ⟨bitsSound_step h.1 fresh, List.nodup_cons.mpr ⟨fresh,h.2.1⟩,
      fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ hd) (h.2.2 j)⟩
  · exact h

private theorem valid_fold {b z : ℕ} (hz : 0 < z) (src : List ℕ) (state : Replay.Low)
    (h : Valid b state) (nd : src.Nodup)
    (fresh : ∀ d ∈ src, d*z ∉ state.ds)
    (div : ∀ d ∈ src, d*z ∣ b) :
    Valid b (src.foldl (fun acc d => addOne acc (d*z)) state) := by
  induction src generalizing state with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨dnot,dsnd⟩ := List.nodup_cons.mp nd
    apply ih (addOne state (d*z)) (valid_add h (fresh d (by simp)) (div d (by simp))) dsnd
    · intro j hj
      have old := fresh j (List.mem_cons_of_mem d hj)
      have neq : j*z ≠ d*z := fun h => dnot (Nat.eq_of_mul_eq_mul_right hz h ▸ hj)
      unfold addOne
      split
      · exact fun hmem => (List.mem_cons.mp hmem).elim neq old
      · exact old
    · exact fun j hj => div j (List.mem_cons_of_mem d hj)

theorem valid_stages {p b : ℕ} {base : Replay.Low} (hp : 0<p) (hpb : ¬ p∣b)
    (hv : Valid b base) (e : ℕ) : Valid (b * p^e) (stages p base e) := by
  induction e with
  | zero => simpa [stages] using hv
  | succ e ih =>
    rw [stages, addLayer]
    have lift : b * p^e ∣ b * p^(e+1) := Nat.mul_dvd_mul_left b
      (pow_dvd_pow p (by omega))
    apply valid_fold (Nat.pow_pos hp) base.ds _ (ih.mono lift) hv.2.1
    · intro d _ old
      exact next_layer_not_dvd hp hpb (ih.2.2 _ old)
    · intro d hd
      exact Nat.mul_dvd_mul (hv.2.2 d hd) dvd_rfl

theorem valid_extend {p b e : ℕ} {base : Replay.Low} (_hb : 0<b) (hp : p.Prime)
    (hpb : ¬p∣b) (hv : Valid b base) : Valid (b*p^e) (extend p e base) := by
  unfold extend
  split
  · exact hv.mono (dvd_mul_right ..)
  · exact valid_stages hp.pos hpb hv e

theorem Valid.pseudo {b n E : ℕ} {s : Replay.Low} (h : Valid b s)
    (hb : 0<b) (bn : b∣n) (lt : b<n)
    (hsig : ArithmeticFunction.sigma 1 n = 2*n+E) (test : s.bits.testBit E = true) :
    n.Pseudoperfect :=
  bitsSound_pseudo h.1 h.2.2 hb bn lt hsig test

theorem Valid.pseudo_of_excess_lt {b n E : ℕ} {s : Replay.Low} (h : Valid b s)
    (bn : b∣n) (lt : E<n)
    (hsig : ArithmeticFunction.sigma 1 n = 2*n+E) (test : s.bits.testBit E = true) :
    n.Pseudoperfect :=
  bitsSound_pseudo_of_excess_lt h.1 h.2.2 bn lt hsig test

end OMA.WeirdEleven.Replay.Low
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve OMA.WeirdEleven
namespace OMA.WeirdTen.Low

/-- The candidate q for exponent one is fixed by the excess. -/
def singles (b s lo bits : ℕ) : Bool :=
  (List.range 98).all fun j =>
    let E := 4*j+2
    let d := 2*b-s
    let q := (s-E)/d
    bits.testBit E || decide (s < E ∨ (s-E)%d ≠ 0 ∨ q < lo ∨ 10^21 ≤ b*q)

/-- At exponent at least two primitivity determines the candidate q. -/
def powers (b s lo bits : ℕ) : Bool :=
  let q := s/(2*b-s)+1
  decide (q<lo ∨ 10^21 ≤ b*q^2) ||
    (List.range 49).all fun e =>
    let m := b*q^e
    let z := s*(geom q e)
    let E := z-2*m
    decide (e < 2 ∨ 10^21 ≤ m ∨ z ≤ 2*m ∨ 390 < E ∨ E%4 ≠ 2) || bits.testBit E

def last (b s lo bits : ℕ) : Bool := singles b s lo bits && powers b s lo bits

private theorem singles_bit {b s lo bits q E : ℕ} (de : s<2*b) (low : lo≤q) (cap : b*q<10^21)
    (le : E≤390) (md : E%4=2) (eq : E+(2*b-s)*q=s) (h : singles b s lo bits=true) :
    bits.testBit E=true := by
  have unit : 0<2*b-s := by omega
  have diff : s-E=(2*b-s)*q := by omega
  have comp : (s-E)/(2*b-s)=q := by rw [diff, Nat.mul_div_cancel_left _ unit]
  have mult : (s-E)%(2*b-s)=0 := by simp [diff]
  have idx : E/4 ∈ List.range 98 := List.mem_range.mpr (by omega)
  have num : 4*(E/4)+2=E := by omega
  simp only [singles,List.all_eq_true] at h
  specialize h (E/4) idx
  rw [num] at h
  simp only [Bool.or_eq_true,decide_eq_true_eq,comp,mult] at h
  rcases h with h | h
  · exact h
  · omega

private theorem powers_bit {b s lo bits q e E : ℕ} (low : lo≤q) (cap : b*q^e<10^21)
    (le : E≤390) (md : E%4=2) (_pos : 0<E) (ee : 2≤e) (eb : e<49)
    (qe : q=s/(2*b-s)+1) (eq : s*geom q e = 2*(b*q^e)+E) (h : powers b s lo bits=true) :
    bits.testBit E=true := by
  have qp : 0 < q := by
    rw [qe]
    exact Nat.succ_pos _
  have bound2 := (Nat.mul_le_mul_left b (Nat.pow_le_pow_right qp ee)).trans_lt cap
  have ea : s*geom q e-2*(b*q^e)=E := by omega
  simp only [powers,←qe,not_lt_of_ge low,not_le_of_gt bound2,false_or,decide_false,
    Bool.false_or,List.all_eq_true] at h
  specialize h e (List.mem_range.mpr eb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,ea] at h
  rcases h with h | h
  · omega
  · exact h

private theorem deficient_of_sigma {b : ℕ} (h : sigma 1 b < 2*b) : b.Deficient := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change b.properDivisors.sum id+b < 2*b at h
  change b.properDivisors.sum id<b
  omega

theorem last_bit {n E lo q e : ℕ} {pre : List (ℕ×ℕ)} {u : Replay.Low}
    (f : Actual n (pre++[(q,e)])) (floor : lo≤q) (cap : n<10^21) (le : E≤390)
    (md : E%4=2) (pos : 0<E) (eq : sigma 1 n=2*n+E)
    (checked : last (factValue pre) (factSigma pre) lo u.bits = true) : u.bits.testBit E = true := by
  let b := factValue pre
  let s := factSigma pre
  have num : b*q^e=n := by simpa [b,factValue_append_factors,factValue] using f.value
  have sg : s*geom q e=2*(b*q^e)+E := by
    rw [num,←eq,f.sigma_eq,factSigma_append]
    simp [s,factSigma]
  have hp := f.factors (q,e) (List.mem_append_right _ (.head _))
  obtain ⟨vp,_,cop⟩ := factValid_append_split f.valid
  have sEq : sigma 1 b=s := sigmaFact pre vp
  have ex : e<49 := by
    have qp := hp.1.two_le
    have qo := hp.2.1
    have three : 3≤q := by rcases qo with ⟨k,hk⟩; omega
    by_contra! large
    have p := (Nat.pow_le_pow_left three 49).trans
      (Nat.pow_le_pow_right hp.1.pos large)
    have bpos := factValue_pos_of_valid vp
    have bd := p.trans (Nat.le_mul_of_pos_left (q^e) bpos)
    change 3^49≤b*q^e at bd
    rw [num] at bd
    norm_num at bd
    omega
  have deficient : s<2*b := f.deficientPrefix (by simp)
  have bp : b.Deficient := deficient_of_sigma (sEq ▸ deficient)
  have cp : b.Coprime q := by
    apply cop.of_dvd_right
    simp only [factValue,mul_one]
    exact dvd_pow_self q hp.2.2.ne'
  simp only [last,Bool.and_eq_true] at checked
  by_cases one : e=1
  · subst e
    rw [pow_one] at num
    have he : sigma 1 (b*q) = 2*(b*q)+E := by simpa only [num] using eq
    have hh := simple_last_equation hp.1 cp bp he
    rw [sEq] at hh
    exact singles_bit deficient floor (num ▸ cap) le md hh checked.1
  · have ee : 2≤e := by have := hp.2.2; omega
    have d1 := f.deficientPartial (u:=1) (by omega : 1<e)
    simp only [pow_one] at d1
    have ab : (b*q^e).Abundant := num ▸ f.abundant
    have qval := last_prime_of_deficient_prefix hp.1 cp bp (deficient_of_sigma d1) ab
    rw [sEq] at qval
    exact powers_bit floor (num ▸ cap) le md pos ee ex qval sg checked.2

end OMA.WeirdTen.Low
end

section
open OMA.WeirdEleven.Replay

namespace OMA.WeirdEleven

private theorem scanE_at {g period k lo hi bits limit j : ℕ} {useResidue : Bool}
    (scan : scanE g period k lo hi bits useResidue limit = true)
    (hp : 0 < j) (hj : j ≤ limit) :
    (g*j)%4 ≠ 2 ∨ bits.testBit (g*j) = true ∨
      (useResidue = true ∧ residueOut period lo hi ((k*j)%period) = true) := by
  induction limit with
  | zero => omega
  | succ t ih =>
    simp only [scanE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at scan
    rcases eq_or_lt_of_le hj with he | hl
    · subst j
      rcases scan.1 with (bad | bit) | out
      · exact Or.inl bad
      · exact Or.inr (Or.inl bit)
      · exact Or.inr (Or.inr out)
    · exact ih scan.2 (by omega)

private theorem within_residue {m period lo hi r : ℕ} (hp : 0 < period)
    (hl : lo ≤ m) (hh : m ≤ hi) (hr : r = m%period) :
    residueOut period lo hi r = false := by
  subst r
  have hq : m%period + m/period*period = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have hmul : (m/period)*period ≤ hi - m%period := by omega
  have hdiv := (Nat.le_div_iff_mul_le hp).mpr hmul
  have hlast := Nat.mul_le_mul_right period hdiv
  simp only [residueOut, decide_eq_false_iff_not, not_or, not_lt]
  omega

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

/-- A branch closed by scanning all feasible excesses and their congruence classes
already has a subset-sum bit for the actual excess. -/
theorem closed_bits {b s m E lo : ℕ} {low : Replay.Low} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 390)
    (hmod : E % 4 = 2) (hm : 0 < E) (h : Replay.closed b s lo low = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 390/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have finish (k : ℕ) (u : Bool) (good : u = true → (x*k+1)%period = 0)
      (pass : scanE g period k lo hi low.bits u (390/g) = true) :
      low.bits.testBit E = true := by
    rcases scanE_at pass jpos jbound with excluded | bit | ⟨used, outside⟩
    · exact (excluded (hj ▸ hmod)).elim
    · simpa [hj] using bit
    · have eq := linear_branch_residue div' (good used)
      rw [within_residue pm hl maxm eq] at outside
      contradiction
  change (if period > hi/8 ∧ 1 < period then
    scanE g period (negInv x period) lo hi low.bits
      (decide ((x*negInv x period+1)%period = 0)) (390/g)
    else scanE g period 0 lo hi low.bits false (390/g)) = true at h
  split at h
  · exact finish (negInv x period) _ (fun checked => of_decide_eq_true checked) h
  · exact finish 0 false (by simp) h

end OMA.WeirdEleven
end

section
namespace OMA.WeirdEleven.Replay.Paired

/-- Bit e of the lookup is present exactly for a multiple of g which is 2 modulo 4,
between 2 and 390. The fast path only uses the forward membership implication. -/
private def mask (g : ℕ) : ℕ :=
  if g % 4 = 0 ∨ 390 < g then 0 else
    let first := if g % 2 = 0 then g else 2*g
    let step := 2*first
    let count := (390+step-first)/step
    (((1 <<< (step*count)) - 1) / ((1 <<< step) - 1)) <<< first

private theorem mask_table : ∀ a : Fin 390, ∀ b : Fin (390/(a.val+1)+1),
    (a.val+1)*b.val % 4 = 2 → (mask (a.val+1)).testBit ((a.val+1)*b.val) = true := by
  decide +kernel

private theorem mask_hits {g j : ℕ} (hg : 0 < g) (hj : j ≤ 390/g)
    (hm : g*j % 4 = 2) : (mask g).testBit (g*j) = true := by
  have jp : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    simp_all
  have gt : g ≤ 390 := (Nat.le_mul_of_pos_right g jp).trans <| by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hg).mp hj
  let a : Fin 390 := ⟨g-1,by omega⟩
  have ag : a.val+1 = g := by dsimp [a]; omega
  let b : Fin (390/(a.val+1)+1) := ⟨j,by rw [ag]; omega⟩
  have h := mask_table a b
  simpa only [ag, b] using h (by simpa only [ag,b] using hm)

private theorem scan_covered (g period k lo hi bits : ℕ) (u : Bool) {t : ℕ}
    (bound : t ≤ 390/g) (hmask : bits &&& mask g = mask g) :
    scanE g period k lo hi bits u t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scanE, Bool.and_eq_true]
    refine ⟨?_,ih (by omega)⟩
    by_cases hm : g*(t+1)%4 = 2
    · have hg : 0 < g := by
        by_contra! h
        have : g = 0 := by omega
        simp_all
      have hit := mask_hits hg bound hm
      have test := congrArg (fun n : ℕ => n.testBit (g*(t+1))) hmask
      simp only [Nat.testBit_and,hit,Bool.and_true] at test
      simp [test]
    · simp [hm]

/-- Only compute a modular inverse or check individual excesses when the mask
has a bit that the subset-sum search has not already covered. -/
def closed (b s lo : ℕ) (low : Low) : Bool :=
  let g := (2*b).gcd s
  let wanted := mask g
  if (low.bits &&& wanted) == wanted then true else Replay.closed b s lo low

theorem closed_eq (b s lo : ℕ) (low : Low) :
    closed b s lo low = Replay.closed b s lo low := by
  dsimp only [closed]
  split
  · rename_i h
    have cover := beq_iff_eq.mp h
    dsimp only [Replay.closed]
    split <;> exact (scan_covered _ _ _ _ _ _ _ le_rfl cover).symm
  · rfl

theorem closed_bits {b s m E lo : ℕ} {low : Low} (hb : 0 < b) (hs : 0 < s)
    (hd : s ∣ 2*b*m+E) (hl : lo ≤ m) (hc : b*m < 10^21) (he : E ≤ 390)
    (hmod : E%4 = 2) (hm : 0 < E) (h : closed b s lo low = true) :
    low.bits.testBit E = true :=
  OMA.WeirdEleven.closed_bits hb hs hd hl hc he hmod hm ((closed_eq ..).symm.trans h)


private def firstTest (g m k lo hi bits : ℕ) (u : Bool) : Bool :=
  decide (g%4 ≠ 2) || bits.testBit g || (u && residueOut m lo hi (k%m))

private theorem scan_one (g period k lo hi bits : ℕ) (u : Bool) {t : ℕ}
    (hg : 0 < g) (ht : 0 < t) (bound : t ≤ 390/g)
    (hmask : (bits ||| (1 <<< g)) &&& mask g = mask g) :
    scanE g period k lo hi bits u t = firstTest g period k lo hi bits u := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp [scanE,firstTest]
    | succ t =>
      rw [scanE]
      have ok : (g*(t+1+1))%4 ≠ 2 ∨ bits.testBit (g*(t+1+1)) = true := by
        by_cases hm : (g*(t+1+1))%4 = 2
        · right
          have hit := mask_hits hg bound hm
          have hdiff : g ≠ g*(t+1+1) := by
            have h := Nat.mul_lt_mul_of_pos_left (show 1<t+1+1 by omega) hg
            simpa using h.ne
          have test := congrArg (fun w : ℕ => w.testBit (g*(t+1+1))) hmask
          simpa [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, hdiff, hit] using test
        · exact Or.inl hm
      have skip : (decide (g * (t+1+1) % 4 ≠ 2) || bits.testBit (g*(t+1+1)) ||
          (u && residueOut period lo hi (k*(t+1+1)%period))) = true := by
        rcases ok with hm | hb
        · simp [hm]
        · simp [hb]
      rw [skip, Bool.true_and]
      exact ih (by omega) (by omega)

private def scanQuick (g period k lo hi bits : ℕ) (u : Bool) : Bool :=
  let wanted := mask g
  if bits &&& wanted == wanted then true
  else if g ≤ 390 ∧ 0 < g ∧ ((bits ||| (1 <<< g)) &&& wanted == wanted) then
    firstTest g period k lo hi bits u
  else scanE g period k lo hi bits u (390/g)

private theorem scanQuick_eq (g period k lo hi bits : ℕ) (u : Bool) :
    scanQuick g period k lo hi bits u = scanE g period k lo hi bits u (390/g) := by
  dsimp only [scanQuick]
  split
  · rename_i h
    exact (scan_covered _ _ _ _ _ _ _ le_rfl (beq_iff_eq.mp h)).symm
  · split
    · rename_i h
      exact (scan_one _ _ _ _ _ _ _ h.2.1 (Nat.div_pos h.1 h.2.1) le_rfl
        (beq_iff_eq.mp h.2.2)).symm
    · rfl

private def pairBez : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | k+1, a, b, u, v =>
    if b = 0 then (u : ℤ) else
    let r := a%b
    if r = 0 then -(v : ℤ) else
    let t := u + (a/b)*v
    pairBez k r (b%r) t (v+(b/r)*t)

private theorem pairBez_eq (k a b u v : ℕ) :
    pairBez k a b u v = bezout (2*k) a b u (-(v : ℤ)) := by
  induction k generalizing a b u v with
  | zero => rfl
  | succ k ih =>
    by_cases hb : b=0
    · simp [pairBez,bezout,Nat.mul_succ,hb]
    by_cases hr : a%b=0
    · simp [pairBez,bezout,Nat.mul_succ,hb,hr]
    simp only [pairBez,bezout,Nat.mul_succ,if_neg hb,if_neg hr,ih]
    push_cast
    ring_nf

private def pairedInv (x m : ℕ) : ℕ :=
  (-(pairBez 128 x m 1 0) % (m : ℤ)).toNat

private theorem pairedInv_eq (x m : ℕ) : pairedInv x m = negInv x m := by
  simp [pairedInv,negInv,pairBez_eq]

def closed1 (b s lo : ℕ) (low : Low) : Bool :=
  let g := (2*b).gcd s
  let m := s/g
  let hi := (10^21-1)/b
  if m > hi/8 ∧ 1 < m then
    let k := pairedInv (2*b/g) m
    scanQuick g m k lo hi low.bits (decide ((2*b/g*k+1)%m=0))
  else scanQuick g m 0 lo hi low.bits false

theorem closed1_eq (b s lo : ℕ) (low : Low) : closed1 b s lo low = Replay.closed b s lo low := by
  simp only [closed1,Replay.closed,scanQuick_eq,pairedInv_eq]

end OMA.WeirdEleven.Replay.Paired
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven

namespace OMA.WeirdTen.Low

/-- If T=pq and both exponents are one, then σ(T)=T+p+q+1 and its
sum and product determine the discriminant of the pair. -/
def badPair (b s E t : ℕ) : Bool :=
  let total := (2*b*t+E)/s
  let sum := total-t-1
  decide (sum^2<4*t ∨ ¬IsSquare (sum^2-4*t))

def overflow (b s floor bits : ℕ) : Bool :=
  let g := (2*b).gcd s
  let per := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  let k := Replay.negInv x per
  decide (hi < floor^3 ∧ 0 < per ∧ hi/per < 128 ∧ (x*k+1)%per = 0) &&
  (List.range 20).all fun i =>
    let E := 4*i+2
    bits.testBit E || decide (E%g ≠ 0) ||
      (List.range (hi/per+1)).all fun j =>
        let t := (k*(E/g))%per + per*j
        decide (t < floor^2 ∨ hi<t) || badPair b s E t

def primesGuard (sentinel r k s : ℕ) (guard : Bool)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2 || guard
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primesGuard sentinel r k s guard step ps)

def run (sentinel : ℕ) : ℕ → ℕ → ℕ → Replay.Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if cut12 b s z.1 z.2 || Replay.Paired.closed1 b s z.1 low then true
    else if r=0 then last b s z.1 low.bits
    else if r=1 then primesGuard sentinel 1 b s (overflow b s sentinel low.bits)
      (fun p e x y post => run sentinel r x y (Replay.Low.extend p e low) post) ps
    else primes12 sentinel r b s
      (fun p e x y post => run sentinel r x y (Replay.Low.extend p e low) post) ps

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  run sentinel 9 (3^e) ((3^(e+1)-1)/2) (Replay.Low.extend 3 e Replay.Low.initial) ps

end OMA.WeirdTen.Low
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
open OMA.WeirdTen.Low (last overflow primesGuard)
namespace OMA.WeirdTen.Narrow
def addOne (state : Low) (d : ℕ) : Low :=
  if d ≤ 78 then ⟨d :: state.ds, (state.bits ||| (state.bits <<< d)) % 2^79⟩ else state

def addLayer (z : ℕ) (base state : Low) : Low :=
  base.ds.foldl (fun acc d => addOne acc (d*z)) state

def stages (p : ℕ) (base : Low) : ℕ → Low
  | 0 => base
  | e+1 => addLayer (p^(e+1)) base (stages p base e)

def extend (p e : ℕ) (base : Low) : Low :=
  if 78 < p then base else stages p base e

def plain (b s lo : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2*b) s
  let m := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  if m > hi/8 ∧ 1 < m then
    let k := negInv x m
    scanE g m k lo hi low.bits (decide ((x*k+1)%m=0)) (78/g)
  else scanE g m 0 lo hi low.bits false (78/g)

private def mask (g : ℕ) : ℕ :=
  if g % 4 = 0 ∨ 78 < g then 0 else
    let first := if g % 2 = 0 then g else 2*g
    let step := 2*first
    let count := (78+step-first)/step
    (((1 <<< (step*count)) - 1) / ((1 <<< step) - 1)) <<< first

private theorem mask_table : ∀ a : Fin 78, ∀ b : Fin (78/(a.val+1)+1),
    (a.val+1)*b.val % 4 = 2 → (mask (a.val+1)).testBit ((a.val+1)*b.val) = true := by
  decide +kernel

private theorem mask_hits {g j : ℕ} (hg : 0 < g) (hj : j ≤ 78/g)
    (hm : g*j % 4 = 2) : (mask g).testBit (g*j) = true := by
  have jp : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    simp_all
  have gt : g ≤ 78 := (Nat.le_mul_of_pos_right g jp).trans <| by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hg).mp hj
  let a : Fin 78 := ⟨g-1,by omega⟩
  have ag : a.val+1 = g := by dsimp [a]; omega
  let b : Fin (78/(a.val+1)+1) := ⟨j,by rw [ag]; omega⟩
  have h := mask_table a b
  simpa only [ag, b] using h (by simpa only [ag,b] using hm)

private theorem scan_covered (g period k lo hi bits : ℕ) (u : Bool) {t : ℕ}
    (bound : t ≤ 78/g) (hmask : bits &&& mask g = mask g) :
    scanE g period k lo hi bits u t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scanE, Bool.and_eq_true]
    refine ⟨?_,ih (by omega)⟩
    by_cases hm : g*(t+1)%4 = 2
    · have hg : 0 < g := by
        by_contra! h
        have : g = 0 := by omega
        simp_all
      have hit := mask_hits hg bound hm
      have test := congrArg (fun n : ℕ => n.testBit (g*(t+1))) hmask
      simp only [Nat.testBit_and,hit,Bool.and_true] at test
      simp [test]
    · simp [hm]

private def firstTest (g m k lo hi bits : ℕ) (u : Bool) : Bool :=
  decide (g%4 ≠ 2) || bits.testBit g || (u && residueOut m lo hi (k%m))

private theorem scan_one (g period k lo hi bits : ℕ) (u : Bool) {t : ℕ}
    (hg : 0 < g) (ht : 0 < t) (bound : t ≤ 78/g)
    (hmask : (bits ||| (1 <<< g)) &&& mask g = mask g) :
    scanE g period k lo hi bits u t = firstTest g period k lo hi bits u := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp [scanE,firstTest]
    | succ t =>
      rw [scanE]
      have ok : (g*(t+1+1))%4 ≠ 2 ∨ bits.testBit (g*(t+1+1)) = true := by
        by_cases hm : (g*(t+1+1))%4 = 2
        · right
          have hit := mask_hits hg bound hm
          have hdiff : g ≠ g*(t+1+1) := by
            have h := Nat.mul_lt_mul_of_pos_left (show 1<t+1+1 by omega) hg
            simpa using h.ne
          have test := congrArg (fun w : ℕ => w.testBit (g*(t+1+1))) hmask
          simpa [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, hdiff, hit] using test
        · exact Or.inl hm
      have skip : (decide (g * (t+1+1) % 4 ≠ 2) || bits.testBit (g*(t+1+1)) ||
          (u && residueOut period lo hi (k*(t+1+1)%period))) = true := by
        rcases ok with hm | hb
        · simp [hm]
        · simp [hb]
      rw [skip, Bool.true_and]
      exact ih (by omega) (by omega)

private def scanQuick (g period k lo hi bits : ℕ) (u : Bool) : Bool :=
  let wanted := mask g
  if bits &&& wanted == wanted then true
  else if g ≤ 78 ∧ 0 < g ∧ ((bits ||| (1 <<< g)) &&& wanted == wanted) then
    firstTest g period k lo hi bits u
  else scanE g period k lo hi bits u (78/g)

private theorem scanQuick_eq (g period k lo hi bits : ℕ) (u : Bool) :
    scanQuick g period k lo hi bits u = scanE g period k lo hi bits u (78/g) := by
  dsimp only [scanQuick]
  split
  · rename_i h
    exact (scan_covered _ _ _ _ _ _ _ le_rfl (beq_iff_eq.mp h)).symm
  · split
    · rename_i h
      exact (scan_one _ _ _ _ _ _ _ h.2.1 (Nat.div_pos h.1 h.2.1) le_rfl
        (beq_iff_eq.mp h.2.2)).symm
    · rfl

private def pairBez : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | k+1, a, b, u, v =>
    if b = 0 then (u : ℤ) else
    let r := a%b
    if r = 0 then -(v : ℤ) else
    let t := u + (a/b)*v
    pairBez k r (b%r) t (v+(b/r)*t)

private theorem pairBez_eq (k a b u v : ℕ) :
    pairBez k a b u v = bezout (2*k) a b u (-(v : ℤ)) := by
  induction k generalizing a b u v with
  | zero => rfl
  | succ k ih =>
    by_cases hb : b=0
    · simp [pairBez,bezout,Nat.mul_succ,hb]
    by_cases hr : a%b=0
    · simp [pairBez,bezout,Nat.mul_succ,hb,hr]
    simp only [pairBez,bezout,Nat.mul_succ,if_neg hb,if_neg hr,ih]
    push_cast
    ring_nf

private def pairedInv (x m : ℕ) : ℕ :=
  (-(pairBez 128 x m 1 0) % (m : ℤ)).toNat

private theorem pairedInv_eq (x m : ℕ) : pairedInv x m = negInv x m := by
  simp [pairedInv,negInv,pairBez_eq]

def closed1 (b s lo : ℕ) (low : Low) : Bool :=
  let g := (2*b).gcd s
  let m := s/g
  let hi := (10^21-1)/b
  if m > hi/8 ∧ 1 < m then
    let k := pairedInv (2*b/g) m
    scanQuick g m k lo hi low.bits (decide ((2*b/g*k+1)%m=0))
  else scanQuick g m 0 lo hi low.bits false

theorem closed1_eq (b s lo : ℕ) (low : Low) : closed1 b s lo low = plain b s lo low := by
  simp only [closed1,plain,scanQuick_eq,pairedInv_eq]

def singles (b s lo bits : ℕ) : Bool :=
  (List.range 20).all fun j =>
    let E := 4*j+2
    let d := 2*b-s
    let q := (s-E)/d
    bits.testBit E || decide (s < E ∨ (s-E)%d ≠ 0 ∨ q < lo ∨ 10^21 ≤ b*q)

/-- At exponent at least two primitivity determines the candidate q. -/
def powers (b s lo bits : ℕ) : Bool :=
  let q := s/(2*b-s)+1
  decide (q<lo ∨ 10^21 ≤ b*q^2) ||
    (List.range 49).all fun e =>
    let m := b*q^e
    let z := s*(geom q e)
    let E := z-2*m
    decide (e < 2 ∨ 10^21 ≤ m ∨ z ≤ 2*m ∨ 78 < E ∨ E%4 ≠ 2) || bits.testBit E

def last (b s lo bits : ℕ) : Bool := singles b s lo bits && powers b s lo bits

def run (sentinel : ℕ) : ℕ → ℕ → ℕ → Replay.Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if cut12 b s z.1 z.2 || closed1 b s z.1 low then true
    else if r=0 then last b s z.1 low.bits
    else if r=1 then primesGuard sentinel 1 b s (overflow b s sentinel low.bits)
      (fun p e x y post => run sentinel r x y (extend p e low) post) ps
    else primes12 sentinel r b s
      (fun p e x y post => run sentinel r x y (extend p e low) post) ps

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  run sentinel 9 (3^e) ((3^(e+1)-1)/2) (extend 3 e Replay.Low.initial) ps

end OMA.WeirdTen.Narrow
end

section
namespace OMA.WeirdEleven.Replay
open OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def factorialBound : ℕ := 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorialBound_eq : factorialBound = Nat.factorial 149 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def primeFilter (n : ℕ) : Bool :=
  if n ≤ 149 then decide n.Prime else n.gcd factorialBound == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeFilter_of_prime {p : ℕ} (hp : p.Prime) : primeFilter p = true := by
  by_cases h : p ≤ 149
  · simp [primeFilter, h, hp]
  simp only [primeFilter, h, if_false, beq_iff_eq, factorialBound_eq]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem atlasRange (a k : ℕ) : Atlas a (a+k) ((List.range' a k).filter primeFilter) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, primeFilter_of_prime hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem atlasJoin {a b c : ℕ} {xs ys : List ℕ}
    (left : Atlas a b xs) (right : Atlas b c ys) : Atlas a c (xs++ys) := by
  refine ⟨left.le_sentinel.trans right.le_sentinel, ?_, ?_, ?_⟩
  · intro p hp hl hh
    by_cases h : p < b
    · exact List.mem_append_left _ (left.complete p hp hl h)
    · exact List.mem_append_right _ (right.complete p hp (by omega) hh)
  · exact List.pairwise_append.mpr ⟨left.sorted, right.sorted, fun i hi j hj =>
      (left.bounds i hi).2.trans_le (right.bounds j hj).1⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(left.bounds p h).1, (left.bounds p h).2.trans_le right.le_sentinel⟩
    · exact ⟨left.le_sentinel.trans (right.bounds p h).1, (right.bounds p h).2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part0 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert0 : Atlas 4 431 part0 := by
  have h : part0 = (List.range' 4 427).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4 427

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part1 : List ℕ := [431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert1 : Atlas 431 967 part1 := by
  have h : part1 = (List.range' 431 536).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 431 536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part2 : List ℕ := [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert2 : Atlas 967 1543 part2 := by
  have h : part2 = (List.range' 967 576).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 967 576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part3 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert3 : Atlas 1543 2141 part3 := by
  have h : part3 = (List.range' 1543 598).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 1543 598

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part4 : List ℕ := [2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert4 : Atlas 2141 2767 part4 := by
  have h : part4 = (List.range' 2141 626).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2141 626

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part5 : List ℕ := [2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert5 : Atlas 2767 3457 part5 := by
  have h : part5 = (List.range' 2767 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2767 690

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part6 : List ℕ := [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert6 : Atlas 3457 4091 part6 := by
  have h : part6 = (List.range' 3457 634).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 3457 634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part7 : List ℕ := [4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert7 : Atlas 4091 4787 part7 := by
  have h : part7 = (List.range' 4091 696).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4091 696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part8 : List ℕ := [4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert8 : Atlas 4787 5477 part8 := by
  have h : part8 = (List.range' 4787 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4787 690

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part9 : List ℕ := [5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert9 : Atlas 5477 6163 part9 := by
  have h : part9 = (List.range' 5477 686).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 5477 686

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part10 : List ℕ := [6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert10 : Atlas 6163 6863 part10 := by
  have h : part10 = (List.range' 6163 700).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6163 700

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part11 : List ℕ := [6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert11 : Atlas 6863 7583 part11 := by
  have h : part11 = (List.range' 6863 720).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6863 720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part12 : List ℕ := [7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert12 : Atlas 7583 8311 part12 := by
  have h : part12 = (List.range' 7583 728).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 7583 728

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part13 : List ℕ := [8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert13 : Atlas 8311 9041 part13 := by
  have h : part13 = (List.range' 8311 730).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 8311 730

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part14 : List ℕ := [9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert14 : Atlas 9041 9749 part14 := by
  have h : part14 = (List.range' 9041 708).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9041 708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part15 : List ℕ := [9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert15 : Atlas 9749 10487 part15 := by
  have h : part15 = (List.range' 9749 738).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9749 738

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part16 : List ℕ := [10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert16 : Atlas 10487 11273 part16 := by
  have h : part16 = (List.range' 10487 786).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 10487 786

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part17 : List ℕ := [11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert17 : Atlas 11273 12043 part17 := by
  have h : part17 = (List.range' 11273 770).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 11273 770

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part18 : List ℕ := [12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert18 : Atlas 12043 12763 part18 := by
  have h : part18 = (List.range' 12043 720).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12043 720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part19 : List ℕ := [12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert19 : Atlas 12763 13537 part19 := by
  have h : part19 = (List.range' 12763 774).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12763 774

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part20 : List ℕ := [13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert20 : Atlas 13537 14347 part20 := by
  have h : part20 = (List.range' 13537 810).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 13537 810

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part21 : List ℕ := [14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert21 : Atlas 14347 15091 part21 := by
  have h : part21 = (List.range' 14347 744).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 14347 744

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part22 : List ℕ := [15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert22 : Atlas 15091 15797 part22 := by
  have h : part22 = (List.range' 15091 706).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 15091 706

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part23 : List ℕ := [15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert23 : Atlas 15797 16631 part23 := by
  have h : part23 = (List.range' 15797 834).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 15797 834

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part24 : List ℕ := [16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert24 : Atlas 16631 17417 part24 := by
  have h : part24 = (List.range' 16631 786).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 16631 786

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part25 : List ℕ := [17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert25 : Atlas 17417 18181 part25 := by
  have h : part25 = (List.range' 17417 764).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 17417 764

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part26 : List ℕ := [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert26 : Atlas 18181 19037 part26 := by
  have h : part26 = (List.range' 18181 856).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 18181 856

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part27 : List ℕ := [19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert27 : Atlas 19037 19819 part27 := by
  have h : part27 = (List.range' 19037 782).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19037 782

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part28 : List ℕ := [19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert28 : Atlas 19819 20000 part28 := by
  have h : part28 = (List.range' 19819 181).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19819 181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wide : List ℕ := (part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ part28))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wideAtlas : Atlas 4 20000 wide := (atlasJoin cert0 (atlasJoin cert1 (atlasJoin cert2 (atlasJoin cert3 (atlasJoin cert4 (atlasJoin cert5 (atlasJoin cert6 (atlasJoin cert7 (atlasJoin cert8 (atlasJoin cert9 (atlasJoin cert10 (atlasJoin cert11 (atlasJoin cert12 (atlasJoin cert13 (atlasJoin cert14 (atlasJoin cert15 (atlasJoin cert16 (atlasJoin cert17 (atlasJoin cert18 (atlasJoin cert19 (atlasJoin cert20 (atlasJoin cert21 (atlasJoin cert22 (atlasJoin cert23 (atlasJoin cert24 (atlasJoin cert25 (atlasJoin cert26 (atlasJoin cert27 cert28))))))))))))))))))))))))))))
end OMA.WeirdEleven.Replay
end

section
/- An integer mask records all feasible small excesses before any modular inverse is computed. -/
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
open OMA.WeirdTen.Low (primesGuard overflow)
namespace OMA.WeirdTen.Rapid

structure Gate where
  mask : ℕ
  quotients : List ℕ

def gate (g : ℕ) : Gate :=
  (if g ≤ 39 then (if g ≤ 19 then (if g ≤ 9 then (if g ≤ 4 then (if g ≤ 2 then (if g ≤ 1 then (if g ≤ 0 then ⟨0,[]⟩ else
⟨322380218563901113254980,[2,6,10,14,18,22,26,30,34,38,42,46,50,54,58,62,66,70,74,78]⟩) else
⟨322380218563901113254980,[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39]⟩) else
(if g ≤ 3 then ⟨302305259898749761880128,[2,6,10,14,18,22,26]⟩ else
⟨0,[]⟩)) else
(if g ≤ 7 then (if g ≤ 6 then (if g ≤ 5 then ⟨1180592746618391888896,[2,6,10,14]⟩ else
⟨302305259898749761880128,[1,3,5,7,9,11,13]⟩) else
⟨1180591625115457830912,[2,6,10]⟩) else
(if g ≤ 8 then ⟨0,[]⟩ else
⟨18014398509744128,[2,6]⟩))) else
(if g ≤ 14 then (if g ≤ 12 then (if g ≤ 11 then (if g ≤ 10 then ⟨1180592746618391888896,[1,3,5,7]⟩ else
⟨73786976294842400768,[2,6]⟩) else
⟨0,[]⟩) else
(if g ≤ 13 then ⟨302231454903657360785408,[2,6]⟩ else
⟨1180591625115457830912,[1,3,5]⟩)) else
(if g ≤ 17 then (if g ≤ 16 then (if g ≤ 15 then ⟨1073741824,[2]⟩ else
⟨0,[]⟩) else
⟨17179869184,[2]⟩) else
(if g ≤ 18 then ⟨18014398509744128,[1,3]⟩ else
⟨274877906944,[2]⟩)))) else
(if g ≤ 29 then (if g ≤ 24 then (if g ≤ 22 then (if g ≤ 21 then (if g ≤ 20 then ⟨0,[]⟩ else
⟨4398046511104,[2]⟩) else
⟨73786976294842400768,[1,3]⟩) else
(if g ≤ 23 then ⟨70368744177664,[2]⟩ else
⟨0,[]⟩)) else
(if g ≤ 27 then (if g ≤ 26 then (if g ≤ 25 then ⟨1125899906842624,[2]⟩ else
⟨302231454903657360785408,[1,3]⟩) else
⟨18014398509481984,[2]⟩) else
(if g ≤ 28 then ⟨0,[]⟩ else
⟨288230376151711744,[2]⟩))) else
(if g ≤ 34 then (if g ≤ 32 then (if g ≤ 31 then (if g ≤ 30 then ⟨1073741824,[1]⟩ else
⟨4611686018427387904,[2]⟩) else
⟨0,[]⟩) else
(if g ≤ 33 then ⟨73786976294838206464,[2]⟩ else
⟨17179869184,[1]⟩)) else
(if g ≤ 37 then (if g ≤ 36 then (if g ≤ 35 then ⟨1180591620717411303424,[2]⟩ else
⟨0,[]⟩) else
⟨18889465931478580854784,[2]⟩) else
(if g ≤ 38 then ⟨274877906944,[1]⟩ else
⟨302231454903657293676544,[2]⟩))))) else
(if g ≤ 59 then (if g ≤ 49 then (if g ≤ 44 then (if g ≤ 42 then (if g ≤ 41 then (if g ≤ 40 then ⟨0,[]⟩ else
⟨0,[]⟩) else
⟨4398046511104,[1]⟩) else
(if g ≤ 43 then ⟨0,[]⟩ else
⟨0,[]⟩)) else
(if g ≤ 47 then (if g ≤ 46 then (if g ≤ 45 then ⟨0,[]⟩ else
⟨70368744177664,[1]⟩) else
⟨0,[]⟩) else
(if g ≤ 48 then ⟨0,[]⟩ else
⟨0,[]⟩))) else
(if g ≤ 54 then (if g ≤ 52 then (if g ≤ 51 then (if g ≤ 50 then ⟨1125899906842624,[1]⟩ else
⟨0,[]⟩) else
⟨0,[]⟩) else
(if g ≤ 53 then ⟨0,[]⟩ else
⟨18014398509481984,[1]⟩)) else
(if g ≤ 57 then (if g ≤ 56 then (if g ≤ 55 then ⟨0,[]⟩ else
⟨0,[]⟩) else
⟨0,[]⟩) else
(if g ≤ 58 then ⟨288230376151711744,[1]⟩ else
⟨0,[]⟩)))) else
(if g ≤ 69 then (if g ≤ 64 then (if g ≤ 62 then (if g ≤ 61 then (if g ≤ 60 then ⟨0,[]⟩ else
⟨0,[]⟩) else
⟨4611686018427387904,[1]⟩) else
(if g ≤ 63 then ⟨0,[]⟩ else
⟨0,[]⟩)) else
(if g ≤ 67 then (if g ≤ 66 then (if g ≤ 65 then ⟨0,[]⟩ else
⟨73786976294838206464,[1]⟩) else
⟨0,[]⟩) else
(if g ≤ 68 then ⟨0,[]⟩ else
⟨0,[]⟩))) else
(if g ≤ 74 then (if g ≤ 72 then (if g ≤ 71 then (if g ≤ 70 then ⟨1180591620717411303424,[1]⟩ else
⟨0,[]⟩) else
⟨0,[]⟩) else
(if g ≤ 73 then ⟨0,[]⟩ else
⟨18889465931478580854784,[1]⟩)) else
(if g ≤ 76 then (if g ≤ 75 then ⟨0,[]⟩ else
⟨0,[]⟩) else
(if g ≤ 77 then ⟨0,[]⟩ else
⟨302231454903657293676544,[1]⟩))))))

private theorem gate_table : ∀ x : Fin 78, ∀ j : Fin (78/(x.val+1)+1),
    (x.val+1)*j.val%4=2 →
      (gate (x.val+1)).mask.testBit ((x.val+1)*j.val) = true ∧
      j.val ∈ (gate (x.val+1)).quotients := by decide +kernel

theorem gate_hits {g j : ℕ} (pos : 0 < g) (upper : g ≤ 78) (bound : j ≤ 78/g)
    (md : g*j%4=2) :
    (gate g).mask.testBit (g*j) = true ∧ j ∈ (gate g).quotients := by
  let a : Fin 78 := ⟨g-1,by omega⟩
  have ag : a.val+1=g := by dsimp [a]; omega
  let t : Fin (78/(a.val+1)+1) := ⟨j, by rw [ag]; omega⟩
  simpa only [ag,t] using gate_table a t (by simpa only [ag,t] using md)

private def pairBez : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | k+1, a, b, u, v =>
    if b = 0 then (u : ℤ) else
    let r := a%b
    if r = 0 then -(v : ℤ) else
    let t := u + (a/b)*v
    pairBez k r (b%r) t (v+(b/r)*t)

def inverse (x m : ℕ) : ℕ :=
  (-(pairBez 128 x m 1 0) % (m : ℤ)).toNat

def closed (b s lo : ℕ) (low : Replay.Low) : Bool :=
  let g := (2*b).gcd s
  if 78 < g then true else
    let w := gate g
    if low.bits &&& w.mask == w.mask then true else
      let hi := (10^21-1)/b
      let period := s/g
      if hi/8 < period ∧ 1 < period then
        let x := 2*b/g
        let k := inverse x period
        decide ((x*k+1)%period = 0) &&
          (if (low.bits ||| (1 <<< g)) &&& w.mask == w.mask then
             residueOut period lo hi (k%period)
           else w.quotients.all fun j =>
             low.bits.testBit (g*j) || residueOut period lo hi ((k*j)%period))
      else false

def run (sentinel : ℕ) : ℕ → ℕ → ℕ → Replay.Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if cut12 b s z.1 z.2 || closed b s z.1 low then true
    else if r=0 then Narrow.last b s z.1 low.bits
    else if r=1 then primesGuard sentinel 1 b s (overflow b s sentinel low.bits)
      (fun p e x y post => run sentinel r x y (Narrow.extend p e low) post) ps
    else primes12 sentinel r b s
      (fun p e x y post => run sentinel r x y (Narrow.extend p e low) post) ps

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  run sentinel 9 (3^e) ((3^(e+1)-1)/2) (Narrow.extend 3 e Replay.Low.initial) ps

end OMA.WeirdTen.Rapid
end

section
/- Testing each member of a bounded residue class in descending order. -/

namespace OMA.WeirdTen.Window

def dead (period lo hi res : ℕ) (possible : ℕ → Bool) : Bool :=
  if hi < res then true else
    let last := (hi-res)/period
    (List.range (last+1)).all fun d =>
      let m := res+period*(last-d)
      decide (m<lo) || !(possible m)

theorem not_dead {m period lo hi res : ℕ} {possible : ℕ → Bool}
    (pos : 0 < period) (floor : lo ≤ m) (cap : m ≤ hi)
    (modEq : res = m%period) (passes : possible m = true) :
    dead period lo hi res possible = false := by
  let k := m/period
  let last := (hi-res)/period
  have original : res+period*k=m := by
    rw [modEq]
    exact Nat.mod_add_div _ _
  have rbound : res ≤ hi := by omega
  have prodBound : k*period ≤ hi-res := by
    rw [Nat.mul_comm]
    omega
  have kb : k ≤ last := (Nat.le_div_iff_mul_le pos).mpr prodBound
  have mem : last-k ∈ List.range (last+1) := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  have diff : last-(last-k)=k := Nat.sub_sub_self kb
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [dead,if_neg (by omega : ¬hi<res),List.all_eq_true] at yes
  have h := yes (last-k) mem
  change (decide (res+period*(last-(last-k)) < lo) || !possible (res+period*(last-(last-k)))) = true at h
  simp [diff,original,passes,Nat.not_lt_of_ge floor] at h

end OMA.WeirdTen.Window
end

section
/- A congruence on the remaining product and a necessary test on its divisor sum. -/
open OMA.WeirdEleven
namespace OMA.WeirdTen.Window

def cut (b s lo : ℕ) (low : Replay.Low) (test : ℕ → ℕ → Bool) : Bool :=
  let g := (2*b).gcd s
  if 78 < g then true else
    let w := Rapid.gate g
    if low.bits &&& w.mask == w.mask then true else
      let hi := (10^21-1)/b
      let period := s/g
      if hi/8 < period ∧ 1 < period then
        let x := 2*b/g
        let k := Rapid.inverse x period
        decide ((x*k+1)%period=0) &&
          w.quotients.all fun j =>
            low.bits.testBit (g*j) || dead period lo hi ((k*j)%period) (test (g*j))
      else false

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

theorem cut_bits {b s m E lo : ℕ} {low : Replay.Low} {test : ℕ → ℕ → Bool} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 78)
    (hmod : E % 4 = 2) (hm : 0 < E) (good : test E m = true) (h : cut b s lo low test = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 78/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have gu : g ≤ 78 := (Nat.le_mul_of_pos_right g jpos).trans (hj ▸ hE)
  obtain ⟨hit,mem⟩ := Rapid.gate_hits hg gu jbound (hj ▸ hmod)
  unfold cut at h
  change (if 78 < g then _ else _) = true at h
  rw [if_neg (Nat.not_lt_of_ge gu)] at h
  dsimp only at h
  split at h
  · rename_i covers
    have all : low.bits &&& (Rapid.gate g).mask = (Rapid.gate g).mask := beq_iff_eq.mp covers
    have bit := congrArg (fun z : ℕ => z.testBit (g*j)) all
    rw [hj]
    simpa only [Nat.testBit_and,hit,Bool.and_true] using bit
  · split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      let k := Rapid.inverse x period
      have trueInv : (x*k+1)%period = 0 := h.1
      have found := h.2 j mem
      change (low.bits.testBit (g*j) ||
        dead period lo hi (k*j%period) (test (g*j))) = true at found
      have same := linear_branch_residue div' trueInv
      have notout := not_dead pm hl maxm same (hj ▸ good)
      rw [notout,Bool.or_false] at found
      simpa only [hj] using found
    · contradiction

end OMA.WeirdTen.Window
end

section
namespace OMA.WeirdMean
open OMA.WeirdSeven

private theorem geom_ends (p e : ℕ) (he : 0 < e) : 1+p^e ≤ geom p e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [geom,Finset.sum_range_succ]
    have h : p^0 ≤ ∑ i ∈ Finset.range (e+1), p^i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (p^i)) (Finset.mem_range.mpr (by omega))
    simpa only [pow_zero] using Nat.add_le_add_right h (p^(e+1))

private theorem one_factor (u a : ℝ) (hu : 0<u) (ha : 0<a) :
    (u/a) ^ (u+1)⁻¹ * ((u+1)*a) ≤ u*(a+1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show 0≤(u+1)⁻¹ by positivity) (show 0≤u/(u+1) by positivity)
    (show 0≤u/a by positivity) (show (0:ℝ)≤1 by norm_num)
    (show (u+1)⁻¹ + u/(u+1)=1 by field_simp; ring)
  simp only [Real.one_rpow,mul_one] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0≤(u+1)*a by positivity)
  calc
    _ ≤ _ := h'
    _ = _ := by field_simp; ring

private theorem weighted (xs : List (ℕ×ℕ)) (u : ℝ) (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) :
    (u^xs.length / (factValue xs:ℝ)) ^ (u+1)⁻¹ * ((u+1)^xs.length * (factValue xs:ℝ))
    ≤ u^xs.length * (factSigma xs:ℝ) := by
  induction xs with
  | nil => simp [factValue,factSigma]
  | cons z xs ih =>
    rcases z with ⟨p,e⟩
    obtain ⟨pp,ep⟩ := pos (p,e) (.head _)
    have rest := ih (fun x hx => pos x (.tail _ hx))
    let a : ℝ := (p:ℝ)^e
    let t : ℝ := factValue xs
    have ap : 0<a := by dsimp [a]; positivity
    have tp : 0<t := by
      dsimp only [t]
      exact_mod_cast (show 0<factValue xs by
        suffices ∀ v : List (ℕ×ℕ), (∀ x∈v, 0<x.1) → 0<factValue v from
          this xs (fun x hx => (pos x (.tail _ hx)).1)
        intro v
        induction v with
        | nil => simp [factValue]
        | cons z v hv =>
          intro h
          exact Nat.mul_pos (pow_pos (h z (.head _)) _)
            (hv (fun x hx => h x (.tail _ hx))))
    have g : a+1 ≤ (geom p e:ℝ) := by
      dsimp [a]
      exact_mod_cast (by simpa [Nat.add_comm] using geom_ends p e ep : p^e+1≤geom p e)
    have term := (one_factor u a hu ap).trans (mul_le_mul_of_nonneg_left g hu.le)
    have comb := mul_le_mul term rest
      (by positivity : 0 ≤ (u ^ xs.length / ↑(factValue xs)) ^ (u + 1)⁻¹ *
         ((u + 1) ^ xs.length * ↑(factValue xs))) (by positivity : 0 ≤ u * (geom p e : ℝ))
    simp only [List.length_cons,factValue,factSigma,Nat.cast_mul,Nat.cast_pow,pow_succ]
    change ((u^xs.length*u)/(a*t))^(u+1)⁻¹ * _ ≤ _
    rw [show u^xs.length*u/(a*t) = (u/a)*(u^xs.length/t) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    convert! comb using 1 <;> first | rfl | (try dsimp [a,t]); ring

/-- The geometric mean of 1+1/Q over the prime powers is at least
1+1/u whenever their product is at most u raised to the number of factors. -/
theorem tail_abundance (xs : List (ℕ×ℕ)) {u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (size : factValue xs ≤ u^xs.length) :
    (u+1)^xs.length * factValue xs ≤ u^xs.length * factSigma xs := by
  have w := weighted xs (u:ℝ) (by exact_mod_cast hu) pos
  by_cases z : factValue xs=0
  · simp [z]
  have tp : 0 < (factValue xs:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero z)
  have val : (1:ℝ) ≤ (u:ℝ)^xs.length / (factValue xs:ℝ) :=
    (le_div_iff₀ tp).mpr (by simpa using (show (factValue xs:ℝ) ≤ (u:ℝ)^xs.length by exact_mod_cast size))
  have scale := Real.one_le_rpow val (by positivity : 0 ≤ ((u:ℝ)+1)⁻¹)
  have left := mul_le_mul_of_nonneg_right scale (show 0 ≤ ((u:ℝ)+1)^xs.length * (factValue xs:ℝ) by positivity)
  exact_mod_cast ((by simpa only [one_mul] using left) : ((u:ℝ)+1)^xs.length * (factValue xs:ℝ) ≤ _).trans w

private theorem bernoulli (u r : ℕ) : u^r*(u+r) ≤ u*(u+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have larger := Nat.mul_le_mul_right (u+1) ih
    rw [pow_succ, pow_succ]
    nlinarith only [larger, Nat.zero_le (u^r*r)]

/-- A lower bound using just the first two terms of the binomial expansion. -/
theorem tail_abundance_linear (xs : List (ℕ×ℕ)) {u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (bound : factValue xs ≤ u^xs.length) :
    (u+xs.length)*factValue xs ≤ u*factSigma xs := by
  let r := xs.length
  have a := tail_abundance xs hu pos bound
  have lower : u^r*((u+r)*factValue xs) ≤ u^r*(u*factSigma xs) := calc
    _ = (u^r*(u+r))*factValue xs := by ring
    _ ≤ (u*(u+1)^r)*factValue xs := Nat.mul_le_mul_right _ (bernoulli u r)
    _ = u*((u+1)^r*factValue xs) := by ring
    _ ≤ u*(u^r*factSigma xs) := Nat.mul_le_mul_left _ a
    _ = u^r*(u*factSigma xs) := by ring
  exact Nat.le_of_mul_le_mul_left lower (pow_pos hu _)

/-- An integer-only cut, meaningful for short deficits.  Given a true suffix,
its prefix divisor sum and excess cannot satisfy both numerical inequalities. -/
theorem cheap_exclusion (xs : List (ℕ×ℕ)) {b s E u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (alive : s≤2*b)
    (tailpos : 0<factValue xs) (small : E≤factValue xs)
    (bound : factValue xs ≤ u^xs.length) (cut : (2*b-s+1)*u < s*xs.length)
    (eq : s*factSigma xs = 2*b*factValue xs+E) : False := by
  have lower := tail_abundance_linear xs hu pos bound
  have comb : (s*(u+xs.length))*factValue xs ≤ (u*(2*b+1))*factValue xs := calc
    _ = s*((u+xs.length)*factValue xs) := by ring
    _ ≤ s*(u*factSigma xs) := Nat.mul_le_mul_left _ lower
    _ = u*(2*b*factValue xs+E) := by rw [←eq]; ring
    _ ≤ u*(2*b*factValue xs+factValue xs) := Nat.mul_le_mul_left _ (Nat.add_le_add_left small _)
    _ = (u*(2*b+1))*factValue xs := by ring
  have hi := Nat.le_of_mul_le_mul_right comb tailpos
  have hdef := congrArg (fun t : ℕ => t*u) (Nat.add_sub_of_le alive)
  nlinarith only [hi,hdef,cut]

/-- The executable first-order test. It needs one natural division and a small power. -/
def cut78 (b s lo hi r : ℕ) : Bool :=
  let u := (r*s-1)/(2*b-s+1)
  decide (78≤lo ∧ 0<u ∧ hi≤u^r)

theorem cut78_sound (xs : List (ℕ×ℕ)) {b s E lo hi : ℕ}
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (alive : s≤2*b)
    (Esmall : E≤78) (lb : lo≤factValue xs) (ub : factValue xs≤hi)
    (flag : cut78 b s lo hi xs.length=true) (actual : s*factSigma xs=2*b*factValue xs+E) :
    False := by
  let d := 2*b-s+1
  let u := (xs.length*s-1)/d
  change decide (78≤lo ∧ 0<u ∧ hi≤u^xs.length)=true at flag
  obtain ⟨small,up,bound⟩ := of_decide_eq_true flag
  have npos : 0 < xs.length*s := by
    by_contra! h
    have z : xs.length*s=0 := by omega
    simp [u,z] at up
  have floor : d*u < xs.length*s :=
    (Nat.mul_div_le (xs.length*s-1) d).trans_lt (by omega)
  exact cheap_exclusion xs up pos alive (by omega) (by omega) (ub.trans bound)
    (by simpa [d,Nat.mul_comm] using floor) actual

end OMA.WeirdMean
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven
open OMA.WeirdTen.Low (primesGuard overflow)
namespace OMA.WeirdTen.Combo

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- The table test accepts every true tail of its length and exponent budget. -/
def Sound (test : Test) : Prop :=
  ∀ (p extra : ℕ) (tail : List (ℕ × ℕ)),
    (∀ a ∈ tail, a.1.Prime ∧ p ≤ a.1 ∧ 0 < a.2) →
    (tail.map (fun a => a.2-1)).sum ≤ extra →
    test p tail.length extra (factValue tail) (factSigma tail) = true

def window (test : Test) (r b s lo p : ℕ) (low : Replay.Low) : Bool :=
  let extra := Nat.log p (((10^21-1)/b)/lo)
  let augmentedSigma := s * 2^(r-extra)
  Window.cut b augmentedSigma lo low (fun E m => test p r extra m ((2*b*m+E)/s))

def run (test : Test) (sentinel : ℕ) : ℕ → ℕ → ℕ → Replay.Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if cut12 b s z.1 z.2 || Rapid.closed b s z.1 low ||
       OMA.WeirdMean.cut78 b s z.1 ((10^21-1)/b) (r+1) ||
       (decide (0 < z.1) && window test (r+1) b s z.1 (ps.headD sentinel) low) then true
    else if r=0 then Narrow.last b s z.1 low.bits
    else if r=1 then primesGuard sentinel 1 b s (overflow b s sentinel low.bits)
      (fun p e x y post => run test sentinel r x y (Narrow.extend p e low) post) ps
    else primes12 sentinel r b s
      (fun p e x y post => run test sentinel r x y (Narrow.extend p e low) post) ps

def root (test : Test) (sentinel tails e : ℕ) (ps : List ℕ) : Bool :=
  run test sentinel tails (3^e) ((3^(e+1)-1)/2) (Narrow.extend 3 e Replay.Low.initial) ps

end OMA.WeirdTen.Combo
end

section
namespace OMA.WeirdTen.PairTab

def labels9 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0], [1, 2, 16, 18, 19, 20, 22], [11, 24, 29, 29, 32, 32, 33], [7, 12, 27, 30, 33, 33, 33], [3, 9, 13, 28, 33, 33, 33], [4, 5, 10, 14, 33, 33, 33], [6, 8, 21, 23, 33, 33, 33], [15, 17, 25, 26, 33, 33, 33], [11, 24, 29, 31, 33, 33, 33], [7, 12, 27, 30, 33, 33, 33], [3, 9, 13, 28, 33, 33, 33]]

def masks9 : List Nat := [1024, 7083551978303306860544, 7304912916533670321152, 344760425935222077719040, 344778872695788461638144, 344871106417806276907520, 344889553151434625910272, 345037127095503087337984, 345516742471930983269888, 345645869655433060778496, 345904124099403029403136, 345922570810903706739200, 346291505693202531627520, 346937141758872110232064, 347084715720257879668224, 347103162433682702338560, 347315299683148125715456, 347324523371913065799168, 347352193188887730879488, 347942489038828855426048, 347942489038828855491584, 347970159437582644403712, 348237636944283086355456, 348265307343036875267584, 348874049869294304799232, 349132304313264273423872, 349150751058437494668800, 349261431496766350932480, 349298325002505956096512, 349390558712978899123712, 349409005458152120368640, 349427452218718504287744, 349427452218718504353280, 349445898963891725532672]

def labels16 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0], [3, 4, 5, 6, 7, 8, 9], [10, 12, 13, 16, 17, 19, 19], [2, 11, 14, 15, 18, 19, 19], [1, 2, 11, 14, 15, 18, 19], [1, 1, 2, 11, 14, 15, 18], [1, 1, 1, 2, 11, 14, 15], [1, 1, 1, 1, 2, 11, 14], [1, 1, 1, 1, 1, 2, 11], [1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1]]

def masks16 : List Nat := [131072, 1766847065189760469009379982608079610317941132319476720227247324252930048, 1766847170502052137566566686235098064812212975757201008395684192836452352, 1766853804765051509562104652000201095096577349435738236217510865410457600, 1766853804765051509562105569006843658675800929384473607518135991493591040, 1766855489761718230997021389906320254317952738185813431408224989467246592, 1766855489761718230997021389906320254317952738185813431408224990006214656, 1766855911010884906758264087819729180083758591842548100725544064726728704, 1766855911010884906758264133670061308262719770839984869290575323178336256, 1766856016323176575411231808601197816404388303474603481435464861875044352, 454079697333452815563768455993694696259120006240205650868523800417088372736, 454079697445347125461610466957285443777025112491323963477108079534625849344, 454079704494688649419508505842865387762825677550637588943033217095646380032, 454079704600000941088065693463499048780899172974024048602502279090313035776, 454079704606582959317350516806456135280730783801755901551617496213183856640, 454079704606582959317350517723462777844310007381704636922918121339266990080, 454079704632911032234489814398031487746021737973801594274712076997321752576, 454079704632911032234489814455344402906245439447548390235418366070386262016, 454079704634556536791811020441613704621285048361080556149080532273025974272, 454079704634556536791811020498926619781508749834827352109786821346090483712]


def table (M r v : Nat) : Nat :=
  if M = 9 then masks9[(labels9[r]?.getD [])[v]?.getD 0]?.getD 0
  else masks16[(labels16[r]?.getD [])[v]?.getD 0]?.getD 0

def allowed (M r v x y : Nat) : Bool :=
  decide (10 < r ∨ 6 < v) || (table M r v).testBit ((x%M)*M + y%M)

end OMA.WeirdTen.PairTab
end

section
/- Local divisor-sum pairs modulo nine and sixteen. -/
namespace OMA.WeirdTen.Window

def pairTests (floor r extra x y : Nat) : Bool :=
  (if 9 < floor then PairTab.allowed 9 r extra x y else true) &&
  (if 16 < floor then PairTab.allowed 16 r extra x y else true)

end OMA.WeirdTen.Window
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven
open OMA.WeirdEleven.Replay.Forest

open OMA.WeirdTen
namespace OMA.WeirdTen.CombinedEleven

structure Node where
  later : ℕ
  b : ℕ
  s : ℕ
  low : Replay.Low
  pool : List ℕ

def first (e : ℕ) : Node :=
  ⟨9, 3^e, (3^(e+1)-1)/2, Narrow.extend 3 e Replay.Low.initial, Replay.wide⟩

def edge (u : Node) (key : ℕ) : Edge :=
  let i := key/48
  let p := Replay.wide[i]?.getD 0
  let e := key%48+1
  ⟨p,e,u.b*p^e,u.s*((p^(e+1)-1)/(p-1)),Replay.wide.drop (i+1)⟩

def next (u : Node) (key : ℕ) : Node :=
  let a := edge u key
  ⟨u.later-1,a.x,a.y,Narrow.extend a.p a.e u.low,a.post⟩

abbrev Good (u : Node) : Prop := Combo.run Window.pairTests 20000 (u.later+1) u.b u.s u.low u.pool = true

structure Done (u : Node) where
  key : ℕ
  valid : Good (next u key)

def remainder (u : Node) (keys : List ℕ) : Bool :=
  decide (1<u.later) && primes12 20000 u.later u.b u.s (fun p e x y post =>
    decide ((⟨p,e,x,y,post⟩ : Edge) ∈ keys.map (edge u)) ||
    Combo.run Window.pairTests 20000 u.later x y (Narrow.extend p e u.low) post) u.pool

theorem joinKeys (u : Node) (keys : List ℕ) (rest : remainder u keys = true)
    (children : List (Done u)) (same : children.map Done.key = keys) : Good u := by
  simp only [remainder, Bool.and_eq_true, decide_eq_true_eq] at rest
  obtain ⟨hr,rest⟩ := rest
  let checked (a : Edge) := Combo.run Window.pairTests 20000 u.later a.x a.y (Narrow.extend a.p a.e u.low) a.post
  let test (a : Edge) := decide (a ∈ keys.map (edge u)) || checked a
  change primes12 20000 u.later u.b u.s (fun p e x y post => test ⟨p,e,x,y,post⟩) u.pool = true at rest
  rw [enumerate _ _ _ _ test, Bool.and_eq_true, List.all_eq_true] at rest
  change Combo.run Window.pairTests 20000 (u.later+1) u.b u.s u.low u.pool = true
  rw [Combo.run]
  split
  · rfl
  · simp only [show u.later≠0 by omega,show u.later≠1 by omega,if_false]
    change primes12 20000 u.later u.b u.s (fun p e x y post => checked ⟨p,e,x,y,post⟩) u.pool = true
    rw [enumerate _ _ _ _ checked, Bool.and_eq_true, List.all_eq_true]
    refine ⟨rest.1,?_⟩
    intro a ha
    have h := rest.2 a ha
    change (decide (a ∈ keys.map (edge u)) || checked a) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with matchKey | ok
    · rcases List.mem_map.mp (of_decide_eq_true matchKey) with ⟨k,hk,rfl⟩
      rw [← same] at hk
      rcases List.mem_map.mp hk with ⟨v,hv,rfl⟩
      have ok := v.valid
      change Combo.run Window.pairTests 20000 (u.later-1+1) _ _ _ _ = true at ok
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ u.later)] at ok
    · exact ok

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  Combo.run Window.pairTests sentinel 10 (3^e) ((3^(e+1)-1)/2) (Narrow.extend 3 e Replay.Low.initial) ps

theorem result (e : ℕ) (h : Good (first e)) : root 20000 e Replay.wide = true := h

end OMA.WeirdTen.CombinedEleven
end

section
/- The large-excess proof and its finite certificates are from apullin, Left to Solve PR #139751, commit b3ff9f783a2b2711b247de204441dc56c2953aae (Apache-2.0). -/

/- Arithmetic and subset sum lemmas adapted from the merged fourteen-prime leaf. -/

namespace OMA.WeirdTen.High

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem


open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt


theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

/-- A jump at a fixed size cutoff closes the skipped heads and the continuation. -/
theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]


/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle


def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

/-- Keep fixed exponents and cap each open exponent by the integer logarithm
of the leftover size budget. Fresh slots use the ranked prime floors. -/
def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  ((b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).map
    (exponentCapSlot (exponentBudget B b)))

theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :

    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)


theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  let ps := tailPrimeFloor b.next b.remaining
  let ss := b.slots ++ ps.map floorSlot
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) :=
    List.rel_append (numericalFit_of_slotFits hslots)
      (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
        ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
        (tailPrimeFloor_gt_one hnext _) ht)
  have hAeq : number (ss.map Slot.minimum) = A := by
    simp only [ss, A, Box.minimum, List.map_append, number_append]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
        pow_one, ih]
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

/-- Fix all old exponents that cannot grow below the size cutoff in one pass.
The minimum value and the count of fresh factors stay the same. -/
def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []


def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf


theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _


theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

open Finset

def properSum (u : ℕ) : ℕ := ∑ d ∈ u.properDivisors, d

def excess (u : ℕ) : ℕ := properSum u - u

theorem scaledProperSum (u : ℕ) {k : ℕ} (hk : 0 < k) :
    properSum u * k ≤ properSum (u * k) := by
  let f := fun d : ℕ => d * k
  have hsub : u.properDivisors.image f ⊆ (u * k).properDivisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hxd, hxl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hxd k, Nat.mul_lt_mul_of_pos_right hxl hk⟩
  unfold properSum
  rw [Finset.sum_mul]
  have he : (∑ d ∈ u.properDivisors.image f, d) = ∑ d ∈ u.properDivisors, f d := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hk hab
  rw [← he]
  exact Finset.sum_le_sum_of_subset hsub

theorem tail_pow_le {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    simp only [List.length_cons, number_cons, pow_succ]
    have hfirst : p ≤ q ^ e := hpq.trans (by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e from he))
    exact (Nat.mul_le_mul (ih (tailFits_weaken (by omega : p ≤ q + 2) ht)) hfirst).trans_eq
      (Nat.mul_comm _ _)

/-- At a tail with r remaining primes, each is at least the next prime q.
Thus A * q^r is a lower bound on the completed number. Compare the
first q for which the interval could fail with the size cutoff. -/
def liftTailCheck (B m t C G : ℕ) (a p : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let q := firstAllowedOdd p 32
    let u := (a * t + 1 - 2 * C) / G
    decide (B ≤ m * a * (u + 1) ^ (r + 1)) &&
      liftTailCheck B m t C G (a * q) (q + 2) r

theorem sizeBoundsHead {B m t C G a p r : ℕ}
    (ht : 2 * C ≤ t * a + 1) (hB : m * a * p ^ r < B)
    (hgate : B ≤ m * a * ((a * t + 1 - 2 * C) / G + 1) ^ r) :
    p * G + 2 * C ≤ t * a + 1 := by
  let z := a * t + 1 - 2 * C
  have hlim : p ≤ z / G := by
    by_contra! hbad
    have hpow := Nat.pow_le_pow_left (show z / G + 1 ≤ p by omega) r
    exact (hB.not_ge (hgate.trans (Nat.mul_le_mul_left (m * a) hpow)))
  have hmul := (Nat.mul_le_mul_right G hlim).trans
    (by simpa only [mul_comm] using (Nat.mul_div_le z G))
  rw [mul_comm t a] at ht ⊢
  dsimp [z] at hmul
  omega

theorem liftTailCheck_sound {B m t C G P a p u k : ℕ} {ys : Coordinates}
    (hm : 0 < m) (hC : 0 < C) (hG : 0 < G) (htC : 2 * C ≤ t)
    (hlarge : m + 2 * C - 1 ≤ (P + 1) * t)
    (hu : u = m * k) (hk : 0 < k) (ha : a ≤ k) (ha0 : 0 < a)
    (hT : t * k ≤ properSum u) (hp : P ≤ p) (hodd : Odd p)
    (htail : TailFits p ys) (hv : PrimeCoordinates ys) (hcop : u.Coprime (number ys))
    (hsize : u * number ys < B) (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C (properSum u - C))
    (hcheck : liftTailCheck B m t C G a p ys.length = true) :
    Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
  induction ys generalizing a p u k with
  | nil => simpa [number] using hcover
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, hqgt, hq, hoq, he, ht⟩ := htail
    have hhead : firstAllowedOdd p 32 ≤ q := firstAllowedOdd_le_prime hodd hoq hq hpq 32
    have hq0 : 0 < q := hq.pos
    have hpow : 0 < q ^ e := pow_pos hq0 _
    have hpowge : firstAllowedOdd p 32 ≤ q ^ e := hhead.trans
      (by simpa using Nat.pow_le_pow_right hq0 (show 1 ≤ e from he))
    have hpos : 0 < u := hu.symm ▸ Nat.mul_pos hm hk
    have hco : u.Coprime q := hcop.of_dvd_right (by
      rw [number_cons]
      exact (dvd_pow_self q he.ne').trans (dvd_mul_right _ _))
    have hnot : ¬ q ∣ u := hq.coprime_iff_not_dvd.mp hco.symm
    have hval : PrimeCoordinates xs :=
      ⟨fun z hz => hv.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp hv.2).2⟩
    have hqcop : q.Coprime (number xs) := coprime_coordinateProduct hq hval.1
      (fun z hz => ((List.pairwise_cons.mp hv.2).1 z hz).ne)
    have hta : t * a ≤ properSum u := (Nat.mul_le_mul_left t ha).trans hT
    have htca : 2 * C ≤ t * a := htC.trans (Nat.le_mul_of_pos_right _ ha0)
    have htcu : 2 * C ≤ properSum u := htca.trans hta
    have hmin : m * a * q ^ ((q, e) :: xs).length < B := by
      apply lt_of_le_of_lt _ hsize
      rw [hu]
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ha)
      exact tail_pow_le (show TailFits q ((q, e) :: xs) from ⟨le_rfl, hqgt, hq, hoq, he, ht⟩)
    simp only [List.length_cons, liftTailCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hsmall : q * G + 2 * C ≤ properSum u + 1 :=
      (sizeBoundsHead (by omega : 2 * C ≤ t * a + 1) hmin hcheck.1).trans
        (Nat.add_le_add_right hta 1)
    have hbudget : u + 2 * C ≤ (q + 1) * properSum u + 1 := by
      have hh : m + (2 * C - 1) ≤ (P + 1) * t := by omega
      have h1 := Nat.mul_le_mul_right k hh
      have h2 := Nat.mul_le_mul (show P + 1 ≤ q + 1 by omega) hT
      rw [Nat.add_mul, Nat.mul_assoc] at h1
      have h3 := Nat.le_mul_of_pos_right (2 * C - 1) hk
      omega
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hpos hq hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG htcu hcover hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hnew : Covered (u * q ^ e).properDivisors C (properSum (u * q ^ e) - C) :=
      hlift hcover hsmall (by
        rw [Nat.add_mul, Nat.one_mul] at hbudget
        change u + 2 * C ≤ properSum u + q * properSum u + 1
        omega) e
    rw [number_cons, ← Nat.mul_assoc] at hsize ⊢
    have hupos : 0 < u * q ^ e := Nat.mul_pos hpos hpow
    have hfpos : 0 < firstAllowedOdd p 32 := (show 0 < p by
      obtain ⟨j, hj⟩ := hodd
      omega).trans_le (firstAllowedOdd_ge _ _)
    have heq : u * q ^ e = m * (k * q ^ e) := by rw [hu, Nat.mul_assoc]
    have hnext := tailFits_weaken (Nat.add_le_add_right hhead 2) ht
    have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
      obtain ⟨j, hj⟩ := firstAllowedOdd_odd hodd 32
      exact ⟨j + 1, by omega⟩
    have hp' : P ≤ firstAllowedOdd p 32 + 2 :=
      hp.trans ((firstAllowedOdd_ge p 32).trans (Nat.le_add_right _ _))
    apply ih heq (Nat.mul_pos hk hpow) (Nat.mul_le_mul ha hpowge)
      (Nat.mul_pos ha0 hfpos) _ hp'
      hodd' hnext hval _ hsize _ hnew hcheck.2
    · rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ hT).trans (scaledProperSum _ hpow)
    · exact Nat.Coprime.mul_left
        (hcop.of_dvd_right (by rw [number_cons]; exact dvd_mul_left _ _))
        (hqcop.pow_left _)
    · exact hlow.mono (properDivisorSubsetOfDvd hupos (dvd_mul_right _ _))

def Box.ClosedWhere (b : Box) (B : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → Q (number (xs ++ ys)) → False

theorem closedWhere_of_closedBelow {b : Box} {B : ℕ} {Q : ℕ → Prop}
    (h : b.ClosedBelow B) : b.ClosedWhere B Q :=
  fun xs ys hm hv hn hw hp _ => h xs ys hm hv hn hw hp

def maxLowGap (data : CentralCoverData) : ℕ :=
  let bits := subsetBits data.seed
  let (_, g) := (List.range (data.low + 1)).foldl (fun (last, g) i =>
    if bits.testBit i then (i, max g (i - last)) else (last, g)) (0, 0)
  g

/-- A certificate uses the first k prime powers to build a short interval,
then lifts it across the known coordinates and the size bounded tail. -/
def coverCheck (B C₀ : ℕ) (b : Box) (k : ℕ) : Bool :=
  let fs := b.minimum
  let ns := number fs
  let T := divisorSum fs - ns
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ ns ∧ 2 * C ≤ divisorSum pre - number pre) &&
  decide (b.remaining = 0 ∨ ns + 2 * C - 1 ≤ (b.next + 1) * T) &&
  liftTailCheck B ns T C G 1 b.next b.remaining &&
  b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
    s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
  knownTailLiftOk C G pre (fs.drop k) &&
  lowDensityOk data.seed C G &&
  data.ok (number pre) (divisorSum pre - number pre)

theorem coverCheck_sound {B C₀ : ℕ} {b : Box} {k : ℕ} {Q : ℕ → Prop}
    (hQ : ∀ u, Q u → C₀ ≤ excess u)
    (hodd : Odd b.next) (hok : coverCheck B C₀ b k = true) :
    b.ClosedWhere B Q := by
  intro xs ys hmatch hv hsize hw _ hqual
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let fs := b.minimum
  let n := number fs
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  let u := number xs
  change PrimeCoordinates fs at hbase
  dsimp only [coverCheck] at hok
  change (decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ n ∧ 2 * C ≤ divisorSum pre - number pre) &&
    decide (b.remaining = 0 ∨ n + 2 * C - 1 ≤ (b.next + 1) * (divisorSum fs - n)) &&
    liftTailCheck B n (divisorSum fs - n) C G 1 b.next b.remaining &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    knownTailLiftOk C G pre (fs.drop k) &&
    lowDensityOk data.seed C G &&
    data.ok (number pre) (divisorSum pre - number pre)) = true at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hg, hc₀, hcn, hcT⟩, hlarge⟩, hcheck⟩, hslots⟩, htail⟩, hlow⟩, hdata⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := prefixCoverFromData hbase hdata hcT hc hg hlow htail
  have hbaseT := properSum_of_validCoordinates hbase
  change properSum n = divisorSum fs - n at hbaseT
  have hct : 2 * C ≤ properSum n := by
    have hpre : PrimeCoordinates pre := by
      have hfull : PrimeCoordinates (pre ++ fs.drop k) := by
        rw [show pre ++ fs.drop k = fs from List.take_append_drop k fs]
        exact hbase
      exact primeCoordinates_left hfull
    have hpreT : properSum (number pre) = divisorSum pre - number pre :=
      properSum_of_validCoordinates hpre
    have hdiv : number pre ∣ n := by
      dsimp [n]
      rw [← List.take_append_drop k fs, number_append]
      exact dvd_mul_right _ _
    exact (hpreT.symm ▸ hcT).trans
      (sum_le_sum_of_subset (properDivisorSubsetOfDvd (number_pos hbase.1) hdiv))
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨j, hj, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * j := heq
  have hnU : n ∣ u := ⟨j, heq'⟩
  have hsub := properDivisorSubsetOfDvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ j) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ fs := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := fs.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    change PrimeCoordinates rest at hrest
    change ¬ q ∣ number rest at hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hco : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot]
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by rw [hnumber']; exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hco, ← divisorSum_eq hrest]
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C (properSum u - C) := by
    rw [heq']
    change Covered n.properDivisors C (divisorSum fs - n - C) at hcert
    rw [← hbaseT] at hcert
    exact cover_mul_existing_prime_factors hn hj hg hct hcert hfixedLow hcofactor
  have hfinal : Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
    rcases hlarge with hz | hlarge
    · have ey : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hz)
      simpa only [ey, show number [] = 1 from rfl, Nat.mul_one] using hpreCover
    · have hs : properSum n * j ≤ properSum u := heq'.symm ▸ scaledProperSum n hj
      rw [← hbaseT] at hcheck hlarge
      rw [← hmatch.2.2] at hcheck
      rw [number_append] at hsize
      exact liftTailCheck_sound hn hc hg hct hlarge heq' hj hj (by decide) hs
        le_rfl hodd hmatch.2.1 hys (coprime_coordinate_concat hv) hsize
        (hfixedLow.mono hsub) hpreCover hcheck
  rw [number_append] at hw hqual
  have hcn' : C ≤ u * number ys := hcn.trans
    (Nat.le_of_dvd hw.1.pos (hnU.trans (dvd_mul_right _ _)))
  have hex : C ≤ excess (u * number ys) := hc₀.trans (hQ _ hqual)
  have htop : u * number ys ≤ properSum (u * number ys) - C := by
    unfold excess at hex
    omega
  obtain ⟨s, hs, ht⟩ := hfinal _ hcn' htop
  exact hw.2 ⟨hw.1.pos, s, hs, ht⟩

theorem where_split_slot {b : Box} {B i : ℕ} {Q : ℕ → Prop} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedWhere B Q)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hf₂, ht, hr⟩ hv hn hw hp hq
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq
  · exact h₂ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq

theorem where_jump_next {ss : List Slot} {B p stop r : ℕ} {Q : ℕ → Prop}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hv hn hw hp hqual
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hv hn hw hp hqual
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hv hn hw hp hqual

theorem where_split_next {ss : List Slot} {B p r : ℕ} {Q : ℕ → Prop}
    (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  apply where_jump_next hskip
  intro q hlo hhi hq hoq
  have heq : q = p := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hoq
    omega
  subst q
  exact htake hq

theorem where_freeze {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedWhere B Q) : b.ClosedWhere B Q := by
  intro xs ys hmatch hcoords hsize hw hproper hqual
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper hqual

def advanceBox (b : Box) : Box := {b with next := firstAllowedOdd b.next 32}

theorem where_advance {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hodd : Odd b.next)
    (h : (advanceBox b).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  have htail : TailFits (firstAllowedOdd b.next 32) ys := by
    cases ys with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨firstAllowedOdd_le_prime hodd hy.2.2.2.1 hy.2.2.1 hy.1 32, hy.2⟩
  exact h xs ys ⟨hx, htail, hlen⟩ hv hn hw hp hqual

theorem where_threshold {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hdef : divisorSum b.minimum < 2 * number b.minimum) (hr : 1 < b.remaining)
    (h : ({b with next := nextThreshold b} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  rcases b with ⟨ss, p, r⟩
  cases r with
  | zero => simp at hr
  | succ r =>
    apply where_jump_next h
    intro q _ hcut _ ho
    apply closedWhere_of_closedBelow
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by simpa using hr)
    have hu := threshold_odd_product_le ho hcut hdef
    let m := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    have hz : 2 * m ≤ 2 * m - s + s := by omega
    have hm := Nat.mul_le_mul_right q hz
    rw [Nat.add_mul] at hm
    rw [Nat.mul_add, Nat.mul_one]
    exact hm.trans (Nat.add_le_add_right hu _)

theorem where_excluded {B : ℕ} {b : Box} {Q : ℕ → Prop} {exc : List ℕ}
    (hQ : ∀ u, Q u → ∀ d ∈ exc, ¬ d ∣ u)
    (h : exc.any (fun d => decide (d ∣ number b.minimum)) = true) :
    b.ClosedWhere B Q := by
  intro xs ys hm _ _ _ _ hqual
  obtain ⟨d, hd, hdiv⟩ := List.any_eq_true.mp h
  exact hQ _ hqual d hd ((of_decide_eq_true hdiv).trans (by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hm.1) _))

def replayCentral (B C : ℕ) (exc : List ℕ) (cut : Box → Bool)
    (suggest : Box → ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let b := advanceBox b
    if cut b then true
    else if exc.any (fun d => decide (d ∣ number b.minimum)) then true
    else if B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod then true
    else
      let b := freezeSizeSlots B b
      if rankedUpperNum b ≤ 2 * rankedUpperDen b then true
      else if 2 * number b.minimum ≤ divisorSum b.minimum then decide (0 < b.remaining)
      else if 0 < suggest b && coverCheck B C b (suggest b) then true
      else if 0 < b.remaining && b.next < nextThreshold b then
        1 < b.remaining && replayCentral B C exc cut suggest fuel {b with next := nextThreshold b}
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
        | some (i, s) =>
          if s.fixed then false
          else replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with fixed := true}} &&
            replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
        | none =>
          match b.remaining with
          | 0 => false
          | r + 1 =>
            (if mayBeOddPrime b.next then
              replayCentral B C exc cut suggest fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
            else true) &&
            replayCentral B C exc cut suggest fuel ⟨b.slots, b.next + 2, r + 1⟩

theorem replayCentral_sound {B C : ℕ} {exc : List ℕ} {cut : Box → Bool}
    {suggest : Box → ℕ} {Q : ℕ → Prop} {fuel : ℕ} {b : Box}
    (hC : ∀ n, Q n → C ≤ excess n)
    (hE : ∀ n, Q n → ∀ d ∈ exc, ¬ d ∣ n)
    (hc : ∀ b, cut b = true → b.ClosedWhere B Q)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral B C exc cut suggest fuel b = true) :
    b.ClosedWhere B Q := by
  induction fuel generalizing b with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayCentral] at h
    apply where_advance hodd
    have hn : 1 < firstAllowedOdd b.next 32 := hnext.trans_le (firstAllowedOdd_ge _ _)
    have ho := firstAllowedOdd_odd hodd 32
    dsimp only at h
    generalize he : advanceBox b = p at h ⊢
    have hnext' : 1 < p.next := by rw [← he]; exact hn
    have hodd' : Odd p.next := by rw [← he]; exact ho
    split at h
    · exact hc _ ‹_›
    split at h
    · exact where_excluded hE ‹_›
    split at h
    · exact closedWhere_of_closedBelow (closeBelow_of_ranked_minimum_ge hodd' ‹_›)
    apply where_freeze hnext' hodd'
    generalize hb : freezeSizeSlots B p = f at h ⊢
    have hnextf : 1 < f.next := by rw [← hb]; exact hnext'
    have hoddf : Odd f.next := by rw [← hb]; exact hodd'
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_of_ranked_upper hnextf hoddf ‹_›) B)
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_minimum_with_tail (of_decide_eq_true h) ‹_›) B)
    split at h
    · exact coverCheck_sound hC hoddf (Bool.and_eq_true_iff.mp ‹_›).2
    split at h
    · next ht =>
      have ht₁ := (Bool.and_eq_true_iff.mp ht).1
      have ht₂ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
      obtain ⟨hr, hrec⟩ := Bool.and_eq_true_iff.mp h
      exact where_threshold (Nat.lt_of_not_ge ‹_›) (of_decide_eq_true hr)
        (ih (hnextf.trans ht₂) (nextThreshold_odd _) hrec)
    split at h
    · next i s hs =>
      have hi : f.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : f.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact where_split_slot hi hf (ih hnextf hoddf h₁) (ih hnextf hoddf h₂)
    · rcases f with ⟨ss, p', r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨htake, hskip⟩ := Bool.and_eq_true_iff.mp h
        have ho' : Odd (p' + 2) := by
          obtain ⟨j, hj⟩ := hoddf
          exact ⟨j + 1, by dsimp at hj; omega⟩
        have hn' : 1 < p' + 2 := by dsimp at hnextf; omega
        apply where_split_next hoddf (ih hn' ho' hskip)
        intro hp
        exact ih hn' ho' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

def rootBox (r : ℕ) : Box := ⟨[⟨3, 1, false⟩], 5, r⟩

theorem rootBox_sound {B r n : ℕ} {Q : ℕ → Prop}
    (hroot : (rootBox r).ClosedWhere B Q) (hsize : n < B) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = r + 1)
    (hQ : Q n) : n.Pseudoperfect := by
  by_contra hn
  obtain ⟨ys, hshape, hlo⟩ := primeCoordinates_three ho h3
  let x := (3, n.factorization 3)
  have hprime : (x :: ys).Pairwise (fun a b => a.1 < b.1) := by
    rw [← hshape]
    exact primeCoordinates_pairwise n
  have hx (y : ℕ × ℕ) (hy : y ∈ x :: ys) : y.1.Prime ∧ 0 < y.2 := by
    rw [← hshape] at hy
    exact primeCoordinates_prime_pos hy
  have hy : TailFits 5 ys := by
    apply tailFits_of_sorted (by decide : 2 < 5) hlo _ (List.pairwise_cons.mp hprime).2
    intro y hy
    have hy' : y ∈ x :: ys := List.mem_cons_of_mem _ hy
    have hmem : y ∈ primeCoordinates n := hshape.symm ▸ hy'
    exact ⟨(hx y hy').1, primeCoordinates_odd ho hmem, (hx y hy').2⟩
  have hlen : ys.length = r := by
    have h := primeCoordinates_length n
    rw [hshape, List.length_cons, hc] at h
    omega
  have he : number ([x] ++ ys) = n := by
    change number ((3, n.factorization 3) :: ys) = n
    rw [← hshape]
    exact primeCoordinates_prod ho.pos.ne'
  have hfit : Slot.Fits ⟨3, 1, false⟩ x :=
    ⟨Nat.prime_three, rfl, Nat.prime_three.factorization_pos_of_dvd ho.pos.ne' h3, by simp⟩
  exact hroot [x] ys ⟨.cons hfit .nil, hy, hlen⟩
    ⟨fun y hy => (hx y hy).1, hprime⟩
    (he.symm ▸ hsize) (he.symm ▸ ⟨ha, hn⟩) (he.symm ▸ hprim) (he.symm ▸ hQ)

def residualCondition (C : ℕ) (exc : List ℕ) (n : ℕ) : Prop :=
  C ≤ excess n ∧ ∀ d ∈ exc, ¬ d ∣ n

inductive VerifiedBoxes (B : ℕ) (Q : ℕ → Prop) : List Box → Prop
  | nil : VerifiedBoxes B Q []
  | cons {b bs} : b.ClosedWhere B Q → VerifiedBoxes B Q bs → VerifiedBoxes B Q (b :: bs)

theorem VerifiedBoxes.sound {B : ℕ} {Q : ℕ → Prop} {cuts : List Box}
    (hf : VerifiedBoxes B Q cuts) {b : Box} (hb : b ∈ cuts) : b.ClosedWhere B Q := by
  induction hf with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

theorem verifyBlock {B C fuel : ℕ} {exc : List ℕ} {b : Box} {cuts : List Box}
    (suggestions : List (Box × ℕ))
    (hf : VerifiedBoxes B (residualCondition C exc) cuts)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral B C exc (fun q => cuts.any (boxEqual q))
      (fun q => ((suggestions.find? (fun entry => boxEqual q entry.1)).map Prod.snd).getD 0)
      fuel b = true) :
    b.ClosedWhere B (residualCondition C exc) := by
  apply replayCentral_sound (fun _ h => h.1) (fun _ h => h.2) _ hnext hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  exact (boxEqual_iff_eq q c).mp he ▸ hf.sound hc

theorem powerSum_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    powerSum p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hpow : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [powerSum, Nat.add_mod, ih, hpow]
    omega

theorem powerSum_odd_exponent_even {p e : ℕ} (hp : Odd p)
    (hodd : Odd (powerSum p e)) : Even e := by
  have h := Nat.odd_iff.mp hodd
  rw [powerSum_mod_two hp] at h
  exact Nat.even_iff.mpr (by omega)

theorem squaredFloor_le_number {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 2 ≤ x.2) : ps.prod ^ 2 ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have h : p ^ 2 ≤ q ^ e :=
        (Nat.pow_le_pow_left hle 2).trans (Nat.pow_le_pow_right hq.pos he)
      simp only [List.prod_cons, mul_pow, number_cons]
      exact Nat.mul_le_mul h
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem even_excess_of_support {r n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (hnA : n.Abundant) (h3 : 3 ∣ n) (hc : n.primeFactors.card = r + 1)
    (hbound : 10 ^ 21 ≤ (3 * (tailPrimeFloor 5 r).prod) ^ 2) :
    Even (excess n) := by
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change _ = properSum n + n at hsum
  have hA : n < properSum n := hnA
  have heq : ∑ d ∈ n.divisors, d = 2 * n + excess n := by
    unfold excess
    omega
  by_contra hnotEven
  have hoE : Odd (excess n) := Nat.not_even_iff_odd.mp hnotEven
  have hoddSum : Odd (∑ d ∈ n.divisors, d) := by
    rw [heq]
    exact ((even_two.mul_right n).add_odd hoE)
  obtain ⟨ys, hshape, hlo⟩ := primeCoordinates_three ho h3
  let x := (3, n.factorization 3)
  have hprime : (x :: ys).Pairwise (fun a b => a.1 < b.1) := by
    rw [← hshape]
    exact primeCoordinates_pairwise n
  have hx (y : ℕ × ℕ) (hy : y ∈ x :: ys) : y.1.Prime ∧ Odd y.1 ∧ 0 < y.2 := by
    have hmem : y ∈ primeCoordinates n := hshape.symm ▸ hy
    exact ⟨(primeCoordinates_prime_pos hmem).1,
      primeCoordinates_odd ho hmem, (primeCoordinates_prime_pos hmem).2⟩
  have hvalid : PrimeCoordinates (x :: ys) := ⟨fun y hy => (hx y hy).1, hprime⟩
  have he : number (x :: ys) = n := by
    change number ((3, n.factorization 3) :: ys) = n
    rw [← hshape]
    exact primeCoordinates_prod ho.pos.ne'
  have hs : Odd (divisorSum (x :: ys)) := by
    rw [divisorSum_eq hvalid, he]
    exact hoddSum
  have hexp (y : ℕ × ℕ) (hy : y ∈ x :: ys) : 2 ≤ y.2 := by
    obtain ⟨_, hodd, hpos⟩ := hx y hy
    have hd : powerSum y.1 y.2 ∣ divisorSum (x :: ys) :=
      List.dvd_prod (List.mem_map_of_mem hy)
    obtain ⟨t, ht⟩ := powerSum_odd_exponent_even hodd (hs.of_dvd_nat hd)
    omega
  have hlen : ys.length = r := by
    have h := primeCoordinates_length n
    rw [hshape, List.length_cons, hc] at h
    omega
  have htail : TailFits 5 ys :=
    tailFits_of_sorted (by decide) hlo (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.mp hprime).2
  have htailProd := squaredFloor_le_number (tailPrimeFloor_correct (by decide) htail r)
    (by rw [tailPrimeFloor_length, hlen]) (fun y hy =>
      ⟨(hx y (List.mem_cons_of_mem _ hy)).1, hexp y (List.mem_cons_of_mem _ hy)⟩)
  have hxpow : 3 ^ 2 ≤ x.1 ^ x.2 :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (hexp x (by simp))
  rw [mul_pow] at hbound
  have hsize := hbound.trans (Nat.mul_le_mul hxpow htailProd)
  rw [← number_cons, he] at hsize
  exact hn.not_ge hsize

end OMA.WeirdTen.High
end

section
namespace OMA.WeirdTen.High

def eleven80HintNum (n : ℕ) : ℕ :=
(if n ≤ 182091 then
(if n ≤ 39195 then
(if n ≤ 20097 then
(if n ≤ 4851 then
(if n ≤ 3135 then
(if n ≤ 2295 then
(if n ≤ 1755 then
(if n ≤ 675 then
(if n ≤ 495 then
(if n = 495 then 3 else 0) else
(if n = 675 then 2 else 0)) else
(if n ≤ 1155 then
(if n = 1155 then 4 else 0) else
(if n ≤ 1365 then
(if n = 1365 then 4 else 0) else
(if n = 1755 then 3 else 0)))) else
(if n ≤ 1995 then
(if n ≤ 1785 then
(if n = 1785 then 4 else 0) else
(if n = 1995 then 3 else 0)) else
(if n ≤ 2079 then
(if n = 2079 then 3 else 0) else
(if n ≤ 2145 then
(if n = 2145 then 4 else 0) else
(if n = 2295 then 3 else 0))))) else
(if n ≤ 2805 then
(if n ≤ 2457 then
(if n ≤ 2415 then
(if n = 2415 then 3 else 0) else
(if n = 2457 then 3 else 0)) else
(if n ≤ 2565 then
(if n = 2565 then 3 else 0) else
(if n ≤ 2625 then
(if n = 2625 then 3 else 0) else
(if n = 2805 then 4 else 0)))) else
(if n ≤ 3003 then
(if n ≤ 2925 then
(if n = 2925 then 3 else 0) else
(if n = 3003 then 4 else 0)) else
(if n ≤ 3045 then
(if n = 3045 then 4 else 0) else
(if n ≤ 3105 then
(if n = 3105 then 3 else 0) else
(if n = 3135 then 4 else 0)))))) else
(if n ≤ 3927 then
(if n ≤ 3675 then
(if n ≤ 3255 then
(if n ≤ 3213 then
(if n = 3213 then 3 else 0) else
(if n = 3255 then 4 else 0)) else
(if n ≤ 3315 then
(if n = 3315 then 4 else 0) else
(if n ≤ 3591 then
(if n = 3591 then 3 else 0) else
(if n = 3675 then 3 else 0)))) else
(if n ≤ 3795 then
(if n ≤ 3705 then
(if n = 3705 then 4 else 0) else
(if n = 3795 then 4 else 0)) else
(if n ≤ 3825 then
(if n = 3825 then 3 else 0) else
(if n ≤ 3915 then
(if n = 3915 then 3 else 0) else
(if n = 3927 then 4 else 0))))) else
(if n ≤ 4389 then
(if n ≤ 4275 then
(if n ≤ 4185 then
(if n = 4185 then 3 else 0) else
(if n = 4275 then 3 else 0)) else
(if n ≤ 4305 then
(if n = 4305 then 4 else 0) else
(if n ≤ 4347 then
(if n = 4347 then 3 else 0) else
(if n = 4389 then 4 else 0)))) else
(if n ≤ 4515 then
(if n ≤ 4485 then
(if n = 4485 then 4 else 0) else
(if n = 4515 then 4 else 0)) else
(if n ≤ 4641 then
(if n = 4641 then 4 else 0) else
(if n ≤ 4785 then
(if n = 4785 then 4 else 0) else
(if n = 4851 then 3 else 0))))))) else
(if n ≤ 10575 then
(if n ≤ 6975 then
(if n ≤ 5481 then
(if n ≤ 5115 then
(if n ≤ 4935 then
(if n = 4935 then 4 else 0) else
(if n = 5115 then 4 else 0)) else
(if n ≤ 5175 then
(if n = 5175 then 3 else 0) else
(if n ≤ 5187 then
(if n = 5187 then 4 else 0) else
(if n = 5481 then 3 else 0)))) else
(if n ≤ 5733 then
(if n ≤ 5655 then
(if n = 5655 then 4 else 0) else
(if n = 5733 then 3 else 0)) else
(if n ≤ 6405 then
(if n = 6405 then 4 else 0) else
(if n ≤ 6525 then
(if n = 6525 then 3 else 0) else
(if n = 6975 then 3 else 0))))) else
(if n ≤ 8379 then
(if n ≤ 7215 then
(if n ≤ 7035 then
(if n = 7035 then 4 else 0) else
(if n = 7215 then 4 else 0)) else
(if n ≤ 7497 then
(if n = 7497 then 3 else 0) else
(if n ≤ 8325 then
(if n = 8325 then 3 else 0) else
(if n = 8379 then 3 else 0)))) else
(if n ≤ 9225 then
(if n ≤ 9009 then
(if n = 9009 then 4 else 0) else
(if n = 9225 then 3 else 0)) else
(if n ≤ 9675 then
(if n = 9675 then 3 else 0) else
(if n ≤ 9945 then
(if n = 9945 then 4 else 0) else
(if n = 10575 then 3 else 0)))))) else
(if n ≤ 15225 then
(if n ≤ 13455 then
(if n ≤ 11781 then
(if n ≤ 11115 then
(if n = 11115 then 4 else 0) else
(if n = 11781 then 4 else 0)) else
(if n ≤ 13167 then
(if n = 13167 then 4 else 0) else
(if n ≤ 13275 then
(if n = 13275 then 3 else 0) else
(if n = 13455 then 4 else 0)))) else
(if n ≤ 13923 then
(if n ≤ 13725 then
(if n = 13725 then 3 else 0) else
(if n = 13923 then 4 else 0)) else
(if n ≤ 14535 then
(if n = 14535 then 4 else 0) else
(if n ≤ 14985 then
(if n = 14985 then 3 else 0) else
(if n = 15225 then 3 else 0))))) else
(if n ≤ 17595 then
(if n ≤ 15939 then
(if n ≤ 15561 then
(if n = 15561 then 4 else 0) else
(if n = 15939 then 4 else 0)) else
(if n ≤ 16275 then
(if n = 16275 then 3 else 0) else
(if n ≤ 16965 then
(if n = 16965 then 4 else 0) else
(if n = 17595 then 4 else 0)))) else
(if n ≤ 19425 then
(if n ≤ 18135 then
(if n = 18135 then 4 else 0) else
(if n ≤ 18837 then
(if n = 18837 then 4 else 0) else
(if n = 19425 then 3 else 0))) else
(if n ≤ 19575 then
(if n = 19575 then 2 else 0) else
(if n ≤ 19665 then
(if n = 19665 then 4 else 0) else
(if n = 20097 then 4 else 0)))))))) else
(if n ≤ 30975 then
(if n ≤ 25389 then
(if n ≤ 23751 then
(if n ≤ 21645 then
(if n ≤ 20925 then
(if n ≤ 20349 then
(if n = 20349 then 4 else 0) else
(if n = 20925 then 2 else 0)) else
(if n ≤ 21483 then
(if n = 21483 then 4 else 0) else
(if n ≤ 21525 then
(if n = 21525 then 3 else 0) else
(if n = 21645 then 3 else 0)))) else
(if n ≤ 22185 then
(if n ≤ 21879 then
(if n = 21879 then 4 else 0) else
(if n = 22185 then 4 else 0)) else
(if n ≤ 22575 then
(if n = 22575 then 3 else 0) else
(if n ≤ 23715 then
(if n = 23715 then 4 else 0) else
(if n = 23751 then 4 else 0))))) else
(if n ≤ 24633 then
(if n ≤ 23985 then
(if n ≤ 23925 then
(if n = 23925 then 3 else 0) else
(if n = 23985 then 3 else 0)) else
(if n ≤ 24225 then
(if n = 24225 then 4 else 0) else
(if n ≤ 24453 then
(if n = 24453 then 4 else 0) else
(if n = 24633 then 4 else 0)))) else
(if n ≤ 24795 then
(if n ≤ 24675 then
(if n = 24675 then 3 else 0) else
(if n = 24795 then 4 else 0)) else
(if n ≤ 24975 then
(if n = 24975 then 2 else 0) else
(if n ≤ 25155 then
(if n = 25155 then 3 else 0) else
(if n = 25389 then 4 else 0)))))) else
(if n ≤ 28305 then
(if n ≤ 27495 then
(if n ≤ 25641 then
(if n ≤ 25575 then
(if n = 25575 then 3 else 0) else
(if n = 25641 then 4 else 0)) else
(if n ≤ 26505 then
(if n = 26505 then 4 else 0) else
(if n ≤ 27195 then
(if n = 27195 then 4 else 0) else
(if n = 27495 then 3 else 0)))) else
(if n ≤ 27675 then
(if n ≤ 27531 then
(if n = 27531 then 4 else 0) else
(if n = 27675 then 2 else 0)) else
(if n ≤ 27825 then
(if n = 27825 then 3 else 0) else
(if n ≤ 28275 then
(if n = 28275 then 4 else 0) else
(if n = 28305 then 4 else 0))))) else
(if n ≤ 29799 then
(if n ≤ 29025 then
(if n ≤ 28413 then
(if n = 28413 then 4 else 0) else
(if n = 29025 then 2 else 0)) else
(if n ≤ 29325 then
(if n = 29325 then 4 else 0) else
(if n ≤ 29601 then
(if n = 29601 then 4 else 0) else
(if n = 29799 then 4 else 0)))) else
(if n ≤ 30225 then
(if n ≤ 30015 then
(if n = 30015 then 4 else 0) else
(if n = 30225 then 4 else 0)) else
(if n ≤ 30303 then
(if n = 30303 then 4 else 0) else
(if n ≤ 30525 then
(if n = 30525 then 3 else 0) else
(if n = 30975 then 3 else 0))))))) else
(if n ≤ 35175 then
(if n ≤ 32775 then
(if n ≤ 31725 then
(if n ≤ 31059 then
(if n ≤ 31005 then
(if n = 31005 then 3 else 0) else
(if n = 31059 then 4 else 0)) else
(if n ≤ 31365 then
(if n = 31365 then 4 else 0) else
(if n ≤ 31635 then
(if n = 31635 then 4 else 0) else
(if n = 31725 then 2 else 0)))) else
(if n ≤ 32025 then
(if n ≤ 31977 then
(if n = 31977 then 4 else 0) else
(if n = 32025 then 3 else 0)) else
(if n ≤ 32085 then
(if n = 32085 then 4 else 0) else
(if n ≤ 32571 then
(if n = 32571 then 4 else 0) else
(if n = 32775 then 4 else 0))))) else
(if n ≤ 33825 then
(if n ≤ 33201 then
(if n ≤ 32895 then
(if n = 32895 then 4 else 0) else
(if n = 33201 then 4 else 0)) else
(if n ≤ 33579 then
(if n = 33579 then 4 else 0) else
(if n ≤ 33705 then
(if n = 33705 then 3 else 0) else
(if n = 33825 then 3 else 0)))) else
(if n ≤ 34515 then
(if n ≤ 34335 then
(if n = 34335 then 3 else 0) else
(if n = 34515 then 3 else 0)) else
(if n ≤ 34713 then
(if n = 34713 then 4 else 0) else
(if n ≤ 35055 then
(if n = 35055 then 4 else 0) else
(if n = 35175 then 3 else 0)))))) else
(if n ≤ 36975 then
(if n ≤ 35775 then
(if n ≤ 35475 then
(if n ≤ 35217 then
(if n = 35217 then 4 else 0) else
(if n = 35475 then 3 else 0)) else
(if n ≤ 35595 then
(if n = 35595 then 3 else 0) else
(if n ≤ 35685 then
(if n = 35685 then 3 else 0) else
(if n = 35775 then 2 else 0)))) else
(if n ≤ 36075 then
(if n ≤ 35955 then
(if n = 35955 then 4 else 0) else
(if n = 36075 then 4 else 0)) else
(if n ≤ 36729 then
(if n = 36729 then 3 else 0) else
(if n ≤ 36765 then
(if n = 36765 then 4 else 0) else
(if n = 36975 then 4 else 0))))) else
(if n ≤ 38295 then
(if n ≤ 37275 then
(if n ≤ 37107 then
(if n = 37107 then 4 else 0) else
(if n = 37275 then 3 else 0)) else
(if n ≤ 37323 then
(if n = 37323 then 4 else 0) else
(if n ≤ 37791 then
(if n = 37791 then 4 else 0) else
(if n = 38295 then 4 else 0)))) else
(if n ≤ 38709 then
(if n ≤ 38325 then
(if n = 38325 then 3 else 0) else
(if n ≤ 38493 then
(if n = 38493 then 4 else 0) else
(if n = 38709 then 4 else 0))) else
(if n ≤ 38775 then
(if n = 38775 then 3 else 0) else
(if n ≤ 38955 then
(if n = 38955 then 4 else 0) else
(if n = 39195 then 3 else 0))))))))) else
(if n ≤ 54243 then
(if n ≤ 46215 then
(if n ≤ 42435 then
(if n ≤ 40887 then
(if n ≤ 39975 then
(if n ≤ 39627 then
(if n ≤ 39525 then
(if n = 39525 then 4 else 0) else
(if n = 39627 then 4 else 0)) else
(if n ≤ 39825 then
(if n = 39825 then 2 else 0) else
(if n ≤ 39897 then
(if n = 39897 then 4 else 0) else
(if n = 39975 then 4 else 0)))) else
(if n ≤ 40185 then
(if n ≤ 40005 then
(if n = 40005 then 3 else 0) else
(if n = 40185 then 4 else 0)) else
(if n ≤ 40455 then
(if n = 40455 then 4 else 0) else
(if n ≤ 40545 then
(if n = 40545 then 4 else 0) else
(if n = 40887 then 4 else 0))))) else
(if n ≤ 41475 then
(if n ≤ 41175 then
(if n ≤ 41013 then
(if n = 41013 then 3 else 0) else
(if n = 41175 then 2 else 0)) else
(if n ≤ 41265 then
(if n = 41265 then 3 else 0) else
(if n ≤ 41325 then
(if n = 41325 then 4 else 0) else
(if n = 41475 then 3 else 0)))) else
(if n ≤ 41925 then
(if n ≤ 41535 then
(if n = 41535 then 3 else 0) else
(if n = 41925 then 4 else 0)) else
(if n ≤ 42021 then
(if n = 42021 then 4 else 0) else
(if n ≤ 42273 then
(if n = 42273 then 3 else 0) else
(if n = 42435 then 4 else 0)))))) else
(if n ≤ 44175 then
(if n ≤ 43407 then
(if n ≤ 43155 then
(if n ≤ 42705 then
(if n = 42705 then 3 else 0) else
(if n = 43155 then 3 else 0)) else
(if n ≤ 43263 then
(if n = 43263 then 4 else 0) else
(if n ≤ 43365 then
(if n = 43365 then 4 else 0) else
(if n = 43407 then 4 else 0)))) else
(if n ≤ 43725 then
(if n ≤ 43575 then
(if n = 43575 then 3 else 0) else
(if n = 43725 then 3 else 0)) else
(if n ≤ 43785 then
(if n = 43785 then 3 else 0) else
(if n ≤ 43911 then
(if n = 43911 then 4 else 0) else
(if n = 44175 then 4 else 0))))) else
(if n ≤ 45135 then
(if n ≤ 44505 then
(if n ≤ 44289 then
(if n = 44289 then 4 else 0) else
(if n = 44505 then 4 else 0)) else
(if n ≤ 44835 then
(if n = 44835 then 4 else 0) else
(if n ≤ 44919 then
(if n = 44919 then 4 else 0) else
(if n = 45135 then 4 else 0)))) else
(if n ≤ 45315 then
(if n ≤ 45225 then
(if n = 45225 then 2 else 0) else
(if n = 45315 then 4 else 0)) else
(if n ≤ 45747 then
(if n = 45747 then 4 else 0) else
(if n ≤ 45825 then
(if n = 45825 then 4 else 0) else
(if n = 46215 then 3 else 0))))))) else
(if n ≤ 50337 then
(if n ≤ 48555 then
(if n ≤ 47175 then
(if n ≤ 46665 then
(if n ≤ 46431 then
(if n = 46431 then 3 else 0) else
(if n = 46665 then 4 else 0)) else
(if n ≤ 46725 then
(if n = 46725 then 3 else 0) else
(if n ≤ 46935 then
(if n = 46935 then 3 else 0) else
(if n = 47175 then 4 else 0)))) else
(if n ≤ 47619 then
(if n ≤ 47565 then
(if n = 47565 then 3 else 0) else
(if n = 47619 then 4 else 0)) else
(if n ≤ 47925 then
(if n = 47925 then 2 else 0) else
(if n ≤ 48321 then
(if n = 48321 then 4 else 0) else
(if n = 48555 then 3 else 0))))) else
(if n ≤ 49077 then
(if n ≤ 48675 then
(if n ≤ 48645 then
(if n = 48645 then 4 else 0) else
(if n = 48675 then 3 else 0)) else
(if n ≤ 48807 then
(if n = 48807 then 4 else 0) else
(if n ≤ 48951 then
(if n = 48951 then 3 else 0) else
(if n = 49077 then 4 else 0)))) else
(if n ≤ 49455 then
(if n ≤ 49245 then
(if n = 49245 then 4 else 0) else
(if n = 49455 then 4 else 0)) else
(if n ≤ 50025 then
(if n = 50025 then 4 else 0) else
(if n ≤ 50325 then
(if n = 50325 then 3 else 0) else
(if n = 50337 then 4 else 0)))))) else
(if n ≤ 52155 then
(if n ≤ 51345 then
(if n ≤ 50925 then
(if n ≤ 50445 then
(if n = 50445 then 3 else 0) else
(if n = 50925 then 3 else 0)) else
(if n ≤ 51129 then
(if n = 51129 then 4 else 0) else
(if n ≤ 51255 then
(if n = 51255 then 4 else 0) else
(if n = 51345 then 4 else 0)))) else
(if n ≤ 51615 then
(if n ≤ 51471 then
(if n = 51471 then 4 else 0) else
(if n = 51615 then 4 else 0)) else
(if n ≤ 51675 then
(if n = 51675 then 4 else 0) else
(if n ≤ 52065 then
(if n = 52065 then 3 else 0) else
(if n = 52155 then 3 else 0))))) else
(if n ≤ 52725 then
(if n ≤ 52185 then
(if n ≤ 52173 then
(if n = 52173 then 4 else 0) else
(if n = 52185 then 4 else 0)) else
(if n ≤ 52275 then
(if n = 52275 then 4 else 0) else
(if n ≤ 52605 then
(if n = 52605 then 4 else 0) else
(if n = 52725 then 4 else 0)))) else
(if n ≤ 53613 then
(if n ≤ 52767 then
(if n = 52767 then 4 else 0) else
(if n ≤ 53025 then
(if n = 53025 then 3 else 0) else
(if n = 53613 then 4 else 0))) else
(if n ≤ 53655 then
(if n = 53655 then 4 else 0) else
(if n ≤ 54075 then
(if n = 54075 then 3 else 0) else
(if n = 54243 then 3 else 0)))))))) else
(if n ≤ 64467 then
(if n ≤ 58425 then
(if n ≤ 56259 then
(if n ≤ 54855 then
(if n ≤ 54495 then
(if n ≤ 54315 then
(if n = 54315 then 4 else 0) else
(if n = 54495 then 4 else 0)) else
(if n ≤ 54549 then
(if n = 54549 then 4 else 0) else
(if n ≤ 54825 then
(if n = 54825 then 4 else 0) else
(if n = 54855 then 4 else 0)))) else
(if n ≤ 55845 then
(if n ≤ 55275 then
(if n = 55275 then 3 else 0) else
(if n = 55845 then 4 else 0)) else
(if n ≤ 56115 then
(if n = 56115 then 4 else 0) else
(if n ≤ 56175 then
(if n = 56175 then 3 else 0) else
(if n = 56259 then 4 else 0))))) else
(if n ≤ 57225 then
(if n ≤ 56745 then
(if n ≤ 56385 then
(if n = 56385 then 4 else 0) else
(if n = 56745 then 3 else 0)) else
(if n ≤ 56889 then
(if n = 56889 then 3 else 0) else
(if n ≤ 57015 then
(if n = 57015 then 4 else 0) else
(if n = 57225 then 3 else 0)))) else
(if n ≤ 57525 then
(if n ≤ 57285 then
(if n = 57285 then 3 else 0) else
(if n = 57525 then 4 else 0)) else
(if n ≤ 57681 then
(if n = 57681 then 4 else 0) else
(if n ≤ 58065 then
(if n = 58065 then 4 else 0) else
(if n = 58425 then 4 else 0)))))) else
(if n ≤ 60435 then
(if n ≤ 59475 then
(if n ≤ 59085 then
(if n ≤ 58575 then
(if n = 58575 then 3 else 0) else
(if n = 59085 then 3 else 0)) else
(if n ≤ 59325 then
(if n = 59325 then 3 else 0) else
(if n ≤ 59409 then
(if n = 59409 then 4 else 0) else
(if n = 59475 then 4 else 0)))) else
(if n ≤ 59985 then
(if n ≤ 59925 then
(if n = 59925 then 4 else 0) else
(if n = 59985 then 4 else 0)) else
(if n ≤ 60225 then
(if n = 60225 then 3 else 0) else
(if n ≤ 60255 then
(if n = 60255 then 3 else 0) else
(if n = 60435 then 4 else 0))))) else
(if n ≤ 62181 then
(if n ≤ 61005 then
(if n ≤ 60705 then
(if n = 60705 then 3 else 0) else
(if n = 61005 then 4 else 0)) else
(if n ≤ 61065 then
(if n = 61065 then 4 else 0) else
(if n ≤ 61275 then
(if n = 61275 then 4 else 0) else
(if n = 62181 then 3 else 0)))) else
(if n ≤ 62595 then
(if n ≤ 62307 then
(if n = 62307 then 4 else 0) else
(if n ≤ 62415 then
(if n = 62415 then 3 else 0) else
(if n = 62595 then 3 else 0))) else
(if n ≤ 63135 then
(if n = 63135 then 4 else 0) else
(if n ≤ 63825 then
(if n = 63825 then 4 else 0) else
(if n = 64467 then 4 else 0))))))) else
(if n ≤ 111969 then
(if n ≤ 71295 then
(if n ≤ 66975 then
(if n ≤ 65565 then
(if n ≤ 65415 then
(if n = 65415 then 4 else 0) else
(if n = 65565 then 4 else 0)) else
(if n ≤ 66033 then
(if n = 66033 then 4 else 0) else
(if n ≤ 66861 then
(if n = 66861 then 4 else 0) else
(if n = 66975 then 4 else 0)))) else
(if n ≤ 69165 then
(if n ≤ 68103 then
(if n = 68103 then 4 else 0) else
(if n = 69165 then 4 else 0)) else
(if n ≤ 69345 then
(if n = 69345 then 4 else 0) else
(if n ≤ 70725 then
(if n = 70725 then 4 else 0) else
(if n = 71295 then 4 else 0))))) else
(if n ≤ 80475 then
(if n ≤ 74175 then
(if n ≤ 73935 then
(if n = 73935 then 4 else 0) else
(if n = 74175 then 4 else 0)) else
(if n ≤ 74235 then
(if n = 74235 then 4 else 0) else
(if n ≤ 74907 then
(if n = 74907 then 4 else 0) else
(if n = 80475 then 4 else 0)))) else
(if n ≤ 86025 then
(if n ≤ 82305 then
(if n = 82305 then 4 else 0) else
(if n = 86025 then 4 else 0)) else
(if n ≤ 95325 then
(if n = 95325 then 4 else 0) else
(if n ≤ 111435 then
(if n = 111435 then 5 else 0) else
(if n = 111969 then 4 else 0)))))) else
(if n ≤ 159285 then
(if n ≤ 146421 then
(if n ≤ 138567 then
(if n ≤ 119691 then
(if n = 119691 then 4 else 0) else
(if n = 138567 then 5 else 0)) else
(if n ≤ 140505 then
(if n = 140505 then 5 else 0) else
(if n ≤ 142857 then
(if n = 142857 then 4 else 0) else
(if n = 146421 then 4 else 0)))) else
(if n ≤ 156009 then
(if n ≤ 150195 then
(if n = 150195 then 5 else 0) else
(if n = 156009 then 5 else 0)) else
(if n ≤ 156519 then
(if n = 156519 then 4 else 0) else
(if n ≤ 158301 then
(if n = 158301 then 4 else 0) else
(if n = 159285 then 5 else 0))))) else
(if n ≤ 167739 then
(if n ≤ 164703 then
(if n ≤ 163647 then
(if n = 163647 then 4 else 0) else
(if n = 164703 then 5 else 0)) else
(if n ≤ 166023 then
(if n = 166023 then 4 else 0) else
(if n ≤ 167055 then
(if n = 167055 then 5 else 0) else
(if n = 167739 then 5 else 0)))) else
(if n ≤ 174933 then
(if n ≤ 170085 then
(if n = 170085 then 5 else 0) else
(if n ≤ 173043 then
(if n = 173043 then 4 else 0) else
(if n = 174933 then 4 else 0))) else
(if n ≤ 179265 then
(if n = 179265 then 5 else 0) else
(if n ≤ 181467 then
(if n = 181467 then 4 else 0) else
(if n = 182091 then 5 else 0)))))))))) else
(if n ≤ 501255 then
(if n ≤ 284115 then
(if n ≤ 236985 then
(if n ≤ 210273 then
(if n ≤ 198645 then
(if n ≤ 190095 then
(if n ≤ 184977 then
(if n ≤ 182595 then
(if n = 182595 then 5 else 0) else
(if n = 184977 then 4 else 0)) else
(if n ≤ 186813 then
(if n = 186813 then 4 else 0) else
(if n ≤ 187473 then
(if n = 187473 then 5 else 0) else
(if n = 190095 then 5 else 0)))) else
(if n ≤ 194649 then
(if n ≤ 193401 then
(if n = 193401 then 4 else 0) else
(if n = 194649 then 5 else 0)) else
(if n ≤ 196707 then
(if n = 196707 then 5 else 0) else
(if n ≤ 198099 then
(if n = 198099 then 4 else 0) else
(if n = 198645 then 5 else 0))))) else
(if n ≤ 206739 then
(if n ≤ 204633 then
(if n ≤ 203205 then
(if n = 203205 then 5 else 0) else
(if n = 204633 then 4 else 0)) else
(if n ≤ 204795 then
(if n = 204795 then 4 else 0) else
(if n ≤ 205905 then
(if n = 205905 then 5 else 0) else
(if n = 206739 then 4 else 0)))) else
(if n ≤ 207669 then
(if n ≤ 207009 then
(if n = 207009 then 4 else 0) else
(if n = 207669 then 5 else 0)) else
(if n ≤ 208335 then
(if n = 208335 then 5 else 0) else
(if n ≤ 208791 then
(if n = 208791 then 4 else 0) else
(if n = 210273 then 5 else 0)))))) else
(if n ≤ 227715 then
(if n ≤ 217005 then
(if n ≤ 211761 then
(if n ≤ 211497 then
(if n = 211497 then 5 else 0) else
(if n = 211761 then 4 else 0)) else
(if n ≤ 214785 then
(if n = 214785 then 4 else 0) else
(if n ≤ 216783 then
(if n = 216783 then 4 else 0) else
(if n = 217005 then 5 else 0)))) else
(if n ≤ 217833 then
(if n ≤ 217107 then
(if n = 217107 then 4 else 0) else
(if n = 217833 then 5 else 0)) else
(if n ≤ 220779 then
(if n = 220779 then 4 else 0) else
(if n ≤ 223665 then
(if n = 223665 then 5 else 0) else
(if n = 227715 then 5 else 0))))) else
(if n ≤ 231363 then
(if n ≤ 228459 then
(if n ≤ 227799 then
(if n = 227799 then 4 else 0) else
(if n = 228459 then 5 else 0)) else
(if n ≤ 229215 then
(if n = 229215 then 5 else 0) else
(if n ≤ 229245 then
(if n = 229245 then 5 else 0) else
(if n = 231363 then 4 else 0)))) else
(if n ≤ 234117 then
(if n ≤ 232323 then
(if n = 232323 then 5 else 0) else
(if n = 234117 then 4 else 0)) else
(if n ≤ 234765 then
(if n = 234765 then 4 else 0) else
(if n ≤ 236379 then
(if n = 236379 then 5 else 0) else
(if n = 236985 then 5 else 0))))))) else
(if n ≤ 256215 then
(if n ≤ 247845 then
(if n ≤ 242535 then
(if n ≤ 238119 then
(if n ≤ 238005 then
(if n = 238005 then 4 else 0) else
(if n = 238119 then 5 else 0)) else
(if n ≤ 240219 then
(if n = 240219 then 4 else 0) else
(if n ≤ 240465 then
(if n = 240465 then 5 else 0) else
(if n = 242535 then 5 else 0)))) else
(if n ≤ 245157 then
(if n ≤ 242649 then
(if n = 242649 then 4 else 0) else
(if n = 245157 then 5 else 0)) else
(if n ≤ 245427 then
(if n = 245427 then 5 else 0) else
(if n ≤ 246753 then
(if n = 246753 then 4 else 0) else
(if n = 247845 then 5 else 0))))) else
(if n ≤ 250971 then
(if n ≤ 249711 then
(if n ≤ 247863 then
(if n = 247863 then 5 else 0) else
(if n = 249711 then 5 else 0)) else
(if n ≤ 250263 then
(if n = 250263 then 4 else 0) else
(if n ≤ 250305 then
(if n = 250305 then 5 else 0) else
(if n = 250971 then 5 else 0)))) else
(if n ≤ 252195 then
(if n ≤ 251937 then
(if n = 251937 then 4 else 0) else
(if n = 252195 then 5 else 0)) else
(if n ≤ 252747 then
(if n = 252747 then 4 else 0) else
(if n ≤ 252909 then
(if n = 252909 then 4 else 0) else
(if n = 256215 then 5 else 0)))))) else
(if n ≤ 268755 then
(if n ≤ 262515 then
(if n ≤ 259935 then
(if n ≤ 257439 then
(if n = 257439 then 5 else 0) else
(if n = 259935 then 5 else 0)) else
(if n ≤ 260145 then
(if n = 260145 then 4 else 0) else
(if n ≤ 260295 then
(if n = 260295 then 5 else 0) else
(if n = 262515 then 5 else 0)))) else
(if n ≤ 264957 then
(if n ≤ 264735 then
(if n = 264735 then 4 else 0) else
(if n = 264957 then 5 else 0)) else
(if n ≤ 266133 then
(if n = 266133 then 5 else 0) else
(if n ≤ 267003 then
(if n = 267003 then 4 else 0) else
(if n = 268755 then 5 else 0))))) else
(if n ≤ 275373 then
(if n ≤ 270351 then
(if n ≤ 269997 then
(if n = 269997 then 5 else 0) else
(if n = 270351 then 4 else 0)) else
(if n ≤ 272835 then
(if n = 272835 then 4 else 0) else
(if n ≤ 273615 then
(if n = 273615 then 5 else 0) else
(if n = 275373 then 4 else 0)))) else
(if n ≤ 280071 then
(if n ≤ 275835 then
(if n = 275835 then 5 else 0) else
(if n ≤ 278103 then
(if n = 278103 then 5 else 0) else
(if n = 280071 then 4 else 0))) else
(if n ≤ 281865 then
(if n = 281865 then 5 else 0) else
(if n ≤ 283605 then
(if n = 283605 then 5 else 0) else
(if n = 284115 then 5 else 0)))))))) else
(if n ≤ 354105 then
(if n ≤ 320943 then
(if n ≤ 300699 then
(if n ≤ 290895 then
(if n ≤ 286713 then
(if n ≤ 284487 then
(if n = 284487 then 5 else 0) else
(if n = 286713 then 4 else 0)) else
(if n ≤ 286935 then
(if n = 286935 then 5 else 0) else
(if n ≤ 288057 then
(if n = 288057 then 5 else 0) else
(if n = 290895 then 5 else 0)))) else
(if n ≤ 293601 then
(if n ≤ 292929 then
(if n = 292929 then 5 else 0) else
(if n = 293601 then 5 else 0)) else
(if n ≤ 294705 then
(if n = 294705 then 4 else 0) else
(if n ≤ 298701 then
(if n = 298701 then 4 else 0) else
(if n = 300699 then 4 else 0))))) else
(if n ≤ 307665 then
(if n ≤ 304695 then
(if n ≤ 303195 then
(if n = 303195 then 5 else 0) else
(if n = 304695 then 4 else 0)) else
(if n ≤ 306153 then
(if n = 306153 then 4 else 0) else
(if n ≤ 306915 then
(if n = 306915 then 5 else 0) else
(if n = 307665 then 4 else 0)))) else
(if n ≤ 313131 then
(if n ≤ 307923 then
(if n = 307923 then 5 else 0) else
(if n = 313131 then 5 else 0)) else
(if n ≤ 315549 then
(if n = 315549 then 4 else 0) else
(if n ≤ 317955 then
(if n = 317955 then 5 else 0) else
(if n = 320943 then 5 else 0)))))) else
(if n ≤ 333207 then
(if n ≤ 324597 then
(if n ≤ 322455 then
(if n ≤ 322371 then
(if n = 322371 then 4 else 0) else
(if n = 322455 then 5 else 0)) else
(if n ≤ 323565 then
(if n = 323565 then 5 else 0) else
(if n ≤ 324105 then
(if n = 324105 then 5 else 0) else
(if n = 324597 then 5 else 0)))) else
(if n ≤ 326895 then
(if n ≤ 326565 then
(if n = 326565 then 4 else 0) else
(if n = 326895 then 5 else 0)) else
(if n ≤ 328335 then
(if n = 328335 then 5 else 0) else
(if n ≤ 328671 then
(if n = 328671 then 4 else 0) else
(if n = 333207 then 4 else 0))))) else
(if n ≤ 338865 then
(if n ≤ 334665 then
(if n ≤ 333465 then
(if n = 333465 then 5 else 0) else
(if n = 334665 then 4 else 0)) else
(if n ≤ 336285 then
(if n = 336285 then 4 else 0) else
(if n ≤ 337635 then
(if n = 337635 then 4 else 0) else
(if n = 338865 then 5 else 0)))) else
(if n ≤ 342495 then
(if n ≤ 339465 then
(if n = 339465 then 5 else 0) else
(if n ≤ 342171 then
(if n = 342171 then 4 else 0) else
(if n = 342495 then 4 else 0))) else
(if n ≤ 343785 then
(if n = 343785 then 5 else 0) else
(if n ≤ 345765 then
(if n = 345765 then 5 else 0) else
(if n = 354105 then 4 else 0))))))) else
(if n ≤ 396459 then
(if n ≤ 376035 then
(if n ≤ 364635 then
(if n ≤ 358545 then
(if n ≤ 354645 then
(if n = 354645 then 4 else 0) else
(if n = 358545 then 5 else 0)) else
(if n ≤ 360195 then
(if n = 360195 then 5 else 0) else
(if n ≤ 364203 then
(if n = 364203 then 4 else 0) else
(if n = 364635 then 4 else 0)))) else
(if n ≤ 370845 then
(if n ≤ 370185 then
(if n = 370185 then 5 else 0) else
(if n = 370845 then 4 else 0)) else
(if n ≤ 372855 then
(if n = 372855 then 5 else 0) else
(if n ≤ 374355 then
(if n = 374355 then 4 else 0) else
(if n = 376035 then 5 else 0))))) else
(if n ≤ 388935 then
(if n ≤ 377895 then
(if n ≤ 376845 then
(if n = 376845 then 5 else 0) else
(if n = 377895 then 5 else 0)) else
(if n ≤ 381969 then
(if n = 381969 then 4 else 0) else
(if n ≤ 387045 then
(if n = 387045 then 4 else 0) else
(if n = 388935 then 4 else 0)))) else
(if n ≤ 392985 then
(if n ≤ 392385 then
(if n = 392385 then 5 else 0) else
(if n = 392985 then 4 else 0)) else
(if n ≤ 394605 then
(if n = 394605 then 4 else 0) else
(if n ≤ 395115 then
(if n = 395115 then 4 else 0) else
(if n = 396459 then 4 else 0)))))) else
(if n ≤ 437265 then
(if n ≤ 415065 then
(if n ≤ 406245 then
(if n ≤ 404055 then
(if n = 404055 then 4 else 0) else
(if n = 406245 then 4 else 0)) else
(if n ≤ 411015 then
(if n = 411015 then 5 else 0) else
(if n ≤ 412155 then
(if n = 412155 then 4 else 0) else
(if n = 415065 then 5 else 0)))) else
(if n ≤ 423765 then
(if n ≤ 422145 then
(if n = 422145 then 4 else 0) else
(if n = 423765 then 4 else 0)) else
(if n ≤ 425115 then
(if n = 425115 then 4 else 0) else
(if n ≤ 436455 then
(if n = 436455 then 4 else 0) else
(if n = 437265 then 4 else 0))))) else
(if n ≤ 458595 then
(if n ≤ 439845 then
(if n ≤ 439635 then
(if n = 439635 then 4 else 0) else
(if n = 439845 then 4 else 0)) else
(if n ≤ 450495 then
(if n = 450495 then 4 else 0) else
(if n ≤ 452235 then
(if n = 452235 then 5 else 0) else
(if n = 458595 then 4 else 0)))) else
(if n ≤ 479385 then
(if n ≤ 461895 then
(if n = 461895 then 4 else 0) else
(if n ≤ 463185 then
(if n = 463185 then 4 else 0) else
(if n = 479385 then 4 else 0))) else
(if n ≤ 485865 then
(if n = 485865 then 4 else 0) else
(if n ≤ 489405 then
(if n = 489405 then 4 else 0) else
(if n = 501255 then 4 else 0))))))))) else
(if n ≤ 4147515 then
(if n ≤ 2514735 then
(if n ≤ 1078539 then
(if n ≤ 601155 then
(if n ≤ 551745 then
(if n ≤ 522315 then
(if n ≤ 508005 then
(if n = 508005 then 4 else 0) else
(if n = 522315 then 4 else 0)) else
(if n ≤ 533655 then
(if n = 533655 then 4 else 0) else
(if n ≤ 544215 then
(if n = 544215 then 5 else 0) else
(if n = 551745 then 4 else 0)))) else
(if n ≤ 581445 then
(if n ≤ 565515 then
(if n = 565515 then 4 else 0) else
(if n = 581445 then 4 else 0)) else
(if n ≤ 584685 then
(if n = 584685 then 4 else 0) else
(if n ≤ 588945 then
(if n = 588945 then 5 else 0) else
(if n = 601155 then 4 else 0))))) else
(if n ≤ 846675 then
(if n ≤ 703575 then
(if n ≤ 642195 then
(if n = 642195 then 4 else 0) else
(if n = 703575 then 4 else 0)) else
(if n ≤ 727425 then
(if n = 727425 then 4 else 0) else
(if n ≤ 798975 then
(if n = 798975 then 4 else 0) else
(if n = 846675 then 4 else 0)))) else
(if n ≤ 880065 then
(if n ≤ 870525 then
(if n = 870525 then 4 else 0) else
(if n = 880065 then 3 else 0)) else
(if n ≤ 942075 then
(if n = 942075 then 4 else 0) else
(if n ≤ 1070325 then
(if n = 1070325 then 4 else 0) else
(if n = 1078539 then 4 else 0)))))) else
(if n ≤ 2192475 then
(if n ≤ 1979685 then
(if n ≤ 1166175 then
(if n ≤ 1100475 then
(if n = 1100475 then 4 else 0) else
(if n = 1166175 then 4 else 0)) else
(if n ≤ 1376067 then
(if n = 1376067 then 4 else 0) else
(if n ≤ 1978575 then
(if n = 1978575 then 5 else 0) else
(if n = 1979685 then 5 else 0)))) else
(if n ≤ 2095569 then
(if n ≤ 2076255 then
(if n = 2076255 then 5 else 0) else
(if n = 2095569 then 5 else 0)) else
(if n ≤ 2157507 then
(if n = 2157507 then 5 else 0) else
(if n ≤ 2164491 then
(if n = 2164491 then 5 else 0) else
(if n = 2192475 then 5 else 0))))) else
(if n ≤ 2435391 then
(if n ≤ 2299425 then
(if n ≤ 2269395 then
(if n = 2269395 then 5 else 0) else
(if n = 2299425 then 5 else 0)) else
(if n ≤ 2300715 then
(if n = 2300715 then 5 else 0) else
(if n ≤ 2322117 then
(if n = 2322117 then 5 else 0) else
(if n = 2435391 then 5 else 0)))) else
(if n ≤ 2459385 then
(if n ≤ 2440809 then
(if n = 2440809 then 5 else 0) else
(if n = 2459385 then 5 else 0)) else
(if n ≤ 2494725 then
(if n = 2494725 then 5 else 0) else
(if n ≤ 2513325 then
(if n = 2513325 then 5 else 0) else
(if n = 2514735 then 5 else 0))))))) else
(if n ≤ 3250755 then
(if n ≤ 2906757 then
(if n ≤ 2771559 then
(if n ≤ 2661939 then
(if n ≤ 2559105 then
(if n = 2559105 then 5 else 0) else
(if n = 2661939 then 5 else 0)) else
(if n ≤ 2688165 then
(if n = 2688165 then 5 else 0) else
(if n ≤ 2764425 then
(if n = 2764425 then 5 else 0) else
(if n = 2771559 then 5 else 0)))) else
(if n ≤ 2835765 then
(if n ≤ 2834175 then
(if n = 2834175 then 5 else 0) else
(if n = 2835765 then 5 else 0)) else
(if n ≤ 2848815 then
(if n = 2848815 then 5 else 0) else
(if n ≤ 2899275 then
(if n = 2899275 then 5 else 0) else
(if n = 2906757 then 5 else 0))))) else
(if n ≤ 3107223 then
(if n ≤ 2945385 then
(if n ≤ 2935395 then
(if n = 2935395 then 5 else 0) else
(if n = 2945385 then 5 else 0)) else
(if n ≤ 2962701 then
(if n = 2962701 then 5 else 0) else
(if n ≤ 3031335 then
(if n = 3031335 then 5 else 0) else
(if n = 3107223 then 5 else 0)))) else
(if n ≤ 3177153 then
(if n ≤ 3168975 then
(if n = 3168975 then 5 else 0) else
(if n = 3177153 then 5 else 0)) else
(if n ≤ 3208455 then
(if n = 3208455 then 5 else 0) else
(if n ≤ 3235095 then
(if n = 3235095 then 5 else 0) else
(if n = 3250755 then 5 else 0)))))) else
(if n ≤ 3692367 then
(if n ≤ 3428235 then
(if n ≤ 3364965 then
(if n ≤ 3263805 then
(if n = 3263805 then 5 else 0) else
(if n = 3364965 then 5 else 0)) else
(if n ≤ 3374505 then
(if n = 3374505 then 5 else 0) else
(if n ≤ 3396267 then
(if n = 3396267 then 5 else 0) else
(if n = 3428235 then 5 else 0)))) else
(if n ≤ 3584835 then
(if n ≤ 3443139 then
(if n = 3443139 then 5 else 0) else
(if n = 3584835 then 5 else 0)) else
(if n ≤ 3618045 then
(if n = 3618045 then 5 else 0) else
(if n ≤ 3618765 then
(if n = 3618765 then 5 else 0) else
(if n = 3692367 then 5 else 0))))) else
(if n ≤ 3832065 then
(if n ≤ 3763431 then
(if n ≤ 3741435 then
(if n = 3741435 then 5 else 0) else
(if n = 3763431 then 5 else 0)) else
(if n ≤ 3794535 then
(if n = 3794535 then 5 else 0) else
(if n ≤ 3798855 then
(if n = 3798855 then 5 else 0) else
(if n = 3832065 then 5 else 0)))) else
(if n ≤ 4027635 then
(if n ≤ 3834525 then
(if n = 3834525 then 5 else 0) else
(if n ≤ 3947013 then
(if n = 3947013 then 5 else 0) else
(if n = 4027635 then 5 else 0))) else
(if n ≤ 4109445 then
(if n = 4109445 then 5 else 0) else
(if n ≤ 4109553 then
(if n = 4109553 then 5 else 0) else
(if n = 4147515 then 5 else 0)))))))) else
(if n ≤ 16224315 then
(if n ≤ 9418017 then
(if n ≤ 6317157 then
(if n ≤ 4696695 then
(if n ≤ 4204755 then
(if n ≤ 4164165 then
(if n = 4164165 then 5 else 0) else
(if n = 4204755 then 5 else 0)) else
(if n ≤ 4224105 then
(if n = 4224105 then 5 else 0) else
(if n ≤ 4367295 then
(if n = 4367295 then 5 else 0) else
(if n = 4696695 then 5 else 0)))) else
(if n ≤ 4776387 then
(if n ≤ 4773555 then
(if n = 4773555 then 5 else 0) else
(if n = 4776387 then 6 else 0)) else
(if n ≤ 5206455 then
(if n = 5206455 then 5 else 0) else
(if n ≤ 5700849 then
(if n = 5700849 then 6 else 0) else
(if n = 6317157 then 6 else 0))))) else
(if n ≤ 7818045 then
(if n ≤ 6727155 then
(if n ≤ 6625311 then
(if n = 6625311 then 6 else 0) else
(if n = 6727155 then 6 else 0)) else
(if n ≤ 7241619 then
(if n = 7241619 then 6 else 0) else
(if n ≤ 7454415 then
(if n = 7454415 then 6 else 0) else
(if n = 7818045 then 6 else 0)))) else
(if n ≤ 8452983 then
(if n ≤ 8059821 then
(if n = 8059821 then 6 else 0) else
(if n = 8452983 then 6 else 0)) else
(if n ≤ 8545305 then
(if n = 8545305 then 6 else 0) else
(if n ≤ 9239307 then
(if n = 9239307 then 6 else 0) else
(if n = 9418017 then 6 else 0)))))) else
(if n ≤ 12576855 then
(if n ≤ 11475735 then
(if n ≤ 10436181 then
(if n ≤ 9636195 then
(if n = 9636195 then 6 else 0) else
(if n = 10436181 then 6 else 0)) else
(if n ≤ 10519821 then
(if n = 10519821 then 5 else 0) else
(if n ≤ 10727085 then
(if n = 10727085 then 6 else 0) else
(if n = 11475735 then 6 else 0)))) else
(if n ≤ 11991885 then
(if n ≤ 11810337 then
(if n = 11810337 then 6 else 0) else
(if n = 11991885 then 6 else 0)) else
(if n ≤ 12456087 then
(if n = 12456087 then 6 else 0) else
(if n ≤ 12538005 then
(if n = 12538005 then 6 else 0) else
(if n = 12576855 then 6 else 0))))) else
(if n ≤ 13271937 then
(if n ≤ 12908973 then
(if n ≤ 12716355 then
(if n = 12716355 then 6 else 0) else
(if n = 12908973 then 6 else 0)) else
(if n ≤ 13065921 then
(if n = 13065921 then 5 else 0) else
(if n ≤ 13149615 then
(if n = 13149615 then 6 else 0) else
(if n = 13271937 then 6 else 0)))) else
(if n ≤ 13967019 then
(if n ≤ 13336665 then
(if n = 13336665 then 6 else 0) else
(if n ≤ 13746795 then
(if n = 13746795 then 6 else 0) else
(if n = 13967019 then 5 else 0))) else
(if n ≤ 15068361 then
(if n = 15068361 then 6 else 0) else
(if n ≤ 15576105 then
(if n = 15576105 then 6 else 0) else
(if n = 16224315 then 6 else 0))))))) else
(if n ≤ 281639745 then
(if n ≤ 197623485 then
(if n ≤ 20828205 then
(if n ≤ 17307945 then
(if n ≤ 16633905 then
(if n = 16633905 then 6 else 0) else
(if n = 17307945 then 5 else 0)) else
(if n ≤ 17894655 then
(if n = 17894655 then 5 else 0) else
(if n ≤ 19654785 then
(if n = 19654785 then 5 else 0) else
(if n = 20828205 then 5 else 0)))) else
(if n ≤ 23175045 then
(if n ≤ 21414915 then
(if n = 21414915 then 5 else 0) else
(if n = 23175045 then 5 else 0)) else
(if n ≤ 89510733 then
(if n = 89510733 then 6 else 0) else
(if n ≤ 192564495 then
(if n = 192564495 then 6 else 0) else
(if n = 197623485 then 6 else 0))))) else
(if n ≤ 247711545 then
(if n ≤ 224132445 then
(if n ≤ 211505265 then
(if n = 211505265 then 6 else 0) else
(if n = 224132445 then 6 else 0)) else
(if n ≤ 230446035 then
(if n = 230446035 then 6 else 0) else
(if n ≤ 233755965 then
(if n = 233755965 then 6 else 0) else
(if n = 247711545 then 6 else 0)))) else
(if n ≤ 254689335 then
(if n ≤ 249825915 then
(if n = 249825915 then 6 else 0) else
(if n = 254689335 then 6 else 0)) else
(if n ≤ 271157805 then
(if n = 271157805 then 6 else 0) else
(if n ≤ 280349595 then
(if n = 280349595 then 6 else 0) else
(if n = 281639745 then 6 else 0)))))) else
(if n ≤ 351928215 then
(if n ≤ 312087285 then
(if n ≤ 285526665 then
(if n ≤ 284385015 then
(if n = 284385015 then 6 else 0) else
(if n = 285526665 then 6 else 0)) else
(if n ≤ 307924965 then
(if n = 307924965 then 6 else 0) else
(if n ≤ 309342015 then
(if n = 309342015 then 6 else 0) else
(if n = 312087285 then 6 else 0)))) else
(if n ≤ 322945695 then
(if n ≤ 313611255 then
(if n = 313611255 then 6 else 0) else
(if n = 322945695 then 6 else 0)) else
(if n ≤ 324242145 then
(if n = 324242145 then 6 else 0) else
(if n ≤ 327311055 then
(if n = 327311055 then 6 else 0) else
(if n = 351928215 then 6 else 0))))) else
(if n ≤ 16059704715 then
(if n ≤ 14739728985 then
(if n ≤ 13419753255 then
(if n = 13419753255 then 7 else 0) else
(if n = 14739728985 then 7 else 0)) else
(if n ≤ 15239380815 then
(if n = 15239380815 then 7 else 0) else
(if n ≤ 15619712805 then
(if n = 15619712805 then 7 else 0) else
(if n = 16059704715 then 7 else 0)))) else
(if n ≤ 19326085335 then
(if n ≤ 16149194595 then
(if n = 16149194595 then 7 else 0) else
(if n ≤ 16604101485 then
(if n = 16604101485 then 7 else 0) else
(if n = 19326085335 then 7 else 0))) else
(if n ≤ 19699687395 then
(if n = 19699687395 then 7 else 0) else
(if n ≤ 20875788135 then
(if n = 20875788135 then 7 else 0) else
(if n = 24729394815 then 7 else 0)))))))))))

def eleven80Hint (b : Box) : ℕ := eleven80HintNum (number b.minimum)

theorem eleven80Block {fuel : ℕ} {b : Box} {cuts : List Box}
    (hf : VerifiedBoxes (10^21) (residualCondition 80 []) cuts)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral (10^21) 80 [] (fun q => cuts.any (boxEqual q)) eleven80Hint fuel b = true) :
    b.ClosedWhere (10^21) (residualCondition 80 []) := by
  apply replayCentral_sound (fun _ h => h.1) (fun _ h => h.2) _ hnext hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  exact (boxEqual_iff_eq q c).mp he ▸ hf.sound hc

end OMA.WeirdTen.High
end

section
namespace OMA.WeirdTen.High
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩],41,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block1 : (⟨[⟨3,3,false⟩,⟨5,1,true⟩],41,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩],37,8⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩],29,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block0 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block4 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩],23,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block3 (.cons eleven80Block1 .nil)) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block5 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩],23,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block6 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],19,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block7 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩],13,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block6 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block8 : (⟨[⟨3,2,false⟩,⟨5,1,false⟩],13,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block4 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block9 : (⟨[⟨3,2,false⟩,⟨11,1,false⟩],13,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block10 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩],11,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block11 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩],11,9⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block5 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block12 : (⟨[⟨3,1,false⟩,⟨5,1,false⟩,⟨7,1,false⟩],11,8⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block2 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block13 : (⟨[⟨3,1,false⟩],11,10⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block9 .nil) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem eleven80Block14 : (⟨[⟨3,1,false⟩],5,10⟩ : Box).ClosedWhere (10^21) (residualCondition 80 []) :=
  eleven80Block (fuel := 160) (.cons eleven80Block12 (.cons eleven80Block7 (.cons eleven80Block8 (.cons eleven80Block10 (.cons eleven80Block11 (.cons eleven80Block13 .nil)))))) (by decide) (by decide) (by decide +kernel)

theorem eleven_high80 {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 11)
    (he : 80 ≤ (∑ d ∈ n.properDivisors, d) - n) : n.Pseudoperfect := by
  apply rootBox_sound (r:=10) (B:=10^21) (Q:=residualCondition 80 []) eleven80Block14 hn ho ha hd h3 hc
  exact ⟨he,by simp⟩

end OMA.WeirdTen.High
end

section
/- Extra powers of two in the divisor sum of the unknown odd prime-power tail. -/

open OMA.WeirdSeven

namespace OMA.WeirdTen

private def repeated (tail : List (ℕ × ℕ)) : ℕ :=
  (tail.filter (fun a => a.2 ≠ 1)).length

private def baseProduct (tail : List (ℕ × ℕ)) : ℕ := (tail.map Prod.fst).prod

/-- Each repeated exponent uses at least one more factor above the lower bound. -/
private theorem tail_mass (p : ℕ) (tail : List (ℕ × ℕ))
    (shape : ∀ a ∈ tail, p ≤ a.1 ∧ 0 < a.1 ∧ 0 < a.2) :
    p ^ repeated tail * baseProduct tail ≤ factValue tail := by
  induction tail with
  | nil => simp [repeated,baseProduct,factValue]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    obtain ⟨pq, qp, ep⟩ := shape _ (.head _)
    have prev := ih (fun a ha => shape a (.tail _ ha))
    by_cases he : e = 1
    · subst e
      simp [repeated, baseProduct, factValue, Nat.mul_comm, Nat.mul_assoc] at prev ⊢
      nlinarith only [Nat.mul_le_mul_right q prev]
    · have qsq : p*q ≤ q^e := (Nat.mul_le_mul_right q pq).trans (by rw [←sq]; exact Nat.pow_le_pow_right qp (by omega))
      have h := Nat.mul_le_mul qsq prev
      simpa [repeated, baseProduct, factValue, he, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Each exponent equal to one contributes an even factor q+1 to σ. -/
private theorem tail_sigma_twos (tail : List (ℕ × ℕ)) (odd : ∀ a ∈ tail, Odd a.1) :
    2 ^ (tail.length - repeated tail) ∣ factSigma tail := by
  induction tail with
  | nil => simp [repeated,factSigma]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    have ht := ih (fun p hp => odd p (.tail _ hp))
    have count : repeated t ≤ t.length := List.length_filter_le ..
    by_cases he : e = 1
    · subst e
      have hq := Nat.odd_iff.mp (odd (q,1) (.head t))
      change q % 2 = 1 at hq
      have even : 2 ∣ geom q 1 := by simp [geom, Finset.sum_range_succ]; omega
      have hsum : t.length + 1 - repeated t = (t.length - repeated t) + 1 := by omega
      have same : repeated ((q,1)::t) = repeated t := by simp [repeated]
      rw [List.length_cons, same, hsum, pow_succ]
      simpa only [factSigma, Nat.mul_comm] using Nat.mul_dvd_mul even ht
    · simpa [repeated, factSigma, he] using ht.trans (dvd_mul_left (factSigma t) (geom q e))

/-- The budget determines how many of the still unknown prime powers must
have exponent one. The result can strengthen the prefix modulus in the sieve. -/
theorem extra_tail_twos {p lo m : ℕ} {tail : List (ℕ × ℕ)} (floor : 1 < p)
    (shape : ∀ a ∈ tail, p ≤ a.1 ∧ 0 < a.1 ∧ 0 < a.2)
    (odd : ∀ a ∈ tail, Odd a.1) (base : lo ≤ (tail.map Prod.fst).prod)
    (pos : 0 < lo) (mass : factValue tail ≤ m) :
    2 ^ (tail.length - Nat.log p (m / lo)) ∣ factSigma tail := by
  have cap : p ^ repeated tail * lo ≤ m :=
    (Nat.mul_le_mul_left _ base).trans ((tail_mass p tail shape).trans mass)
  have exponent := Nat.le_log_of_pow_le floor ((Nat.le_div_iff_mul_le pos).mpr cap)
  exact (Nat.pow_dvd_pow 2 (by omega : tail.length - Nat.log p (m/lo) ≤ tail.length - repeated tail)).trans (tail_sigma_twos tail odd)

end OMA.WeirdTen
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve
namespace OMA.WeirdTen

private theorem minRest_empty (v k : ℕ) : (minRest12 v k []).1 = v^k := by
  cases k <;> simp [minRest12]

theorem minRest_primes {lo v : ℕ} {ps : List ℕ} {tail : List (ℕ × ℕ)}
    (atlas : Atlas lo v ps) (sort : tail.Pairwise (fun a b => a.1 < b.1))
    (shape : ∀ a ∈ tail, a.1.Prime ∧ lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ (tail.map Prod.fst).prod := by
  induction tail generalizing lo ps with
  | nil => simp [minRest12]
  | cons a t ih =>
    have head := shape a (.head _)
    have h := atlas.head_le head.1 head.2
    obtain ⟨larger,ordered⟩ := List.pairwise_cons.mp sort
    cases ps with
    | nil =>
      have rest := ih atlas ordered (fun b hb => shape b (.tail _ hb))
      rw [minRest_empty] at rest ⊢
      simpa [pow_succ', List.length_cons] using Nat.mul_le_mul h rest
    | cons q qs =>
      change q ≤ a.1 at h
      have rest := ih atlas.tail ordered (fun b hb =>
        ⟨(shape b (.tail _ hb)).1, by have := larger b hb; omega⟩)
      simpa [minRest12] using Nat.mul_le_mul h rest

theorem suffix_modulus {n E lo v : ℕ} {pre tail : List (ℕ × ℕ)} {ps : List ℕ}
    (f : Actual n (pre++tail)) (atlas : Atlas lo v ps) (low : 2 ≤ lo)
    (floors : ∀ a∈tail, lo ≤ a.1) (cap : n < 10^21) (eqn : sigma 1 n = 2*n+E)
    (pos : 0 < (minRest12 v tail.length ps).1) :
    factSigma pre * 2 ^ (tail.length - Nat.log lo (((10^21-1)/factValue pre)/(minRest12 v tail.length ps).1))
       ∣ 2*(factValue pre)*(factValue tail) + E := by
  have shape (a) (ha : a∈tail) := f.factors a (List.mem_append_right pre ha)
  have base := minRest_primes atlas (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => ⟨(shape a ha).1,floors a ha⟩)
  have val := f.value
  rw [factValue_append_factors] at val
  have positive : 0 < factValue pre := factValue_pos_of_valid (factValid_append_split f.valid).1
  have room : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm,val]; omega)
  have h := extra_tail_twos low (fun a ha => ⟨floors a ha,(shape a ha).1.pos,(shape a ha).2.2⟩)
    (fun a ha => (shape a ha).2.1) base pos room
  rw [Nat.mul_assoc, val, ← eqn, f.sigma_eq, factSigma_append]
  exact Nat.mul_dvd_mul_left _ h

end OMA.WeirdTen
end

section
/- Bound the sum of the exponents beyond the first copy of each prime. -/
open OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve
namespace OMA.WeirdTen.Window

theorem tail_mass {p : ℕ} (t : List (ℕ × ℕ))
    (shape : ∀ a ∈ t, p ≤ a.1 ∧ 0 < a.2) :
    p ^ (t.map (fun a => a.2-1)).sum * (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    obtain ⟨hq,he⟩ := shape _ (.head _)
    have tail := ih (fun a ha => shape a (.tail _ ha))
    have head : p^(e-1)*q ≤ q^e := by
      have h := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hq (e-1))
      rwa [←pow_succ, Nat.sub_add_cancel he] at h
    have both := Nat.mul_le_mul head tail
    simpa only [List.map_cons,List.sum_cons,List.prod_cons,pow_add,factValue,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using both

theorem budget {n lo v : ℕ} {pre t : List (ℕ × ℕ)} {ps : List ℕ}
    (f : Actual n (pre++t)) (atlas : Atlas lo v ps) (floor : 2 ≤ lo)
    (floors : ∀ a∈t,lo≤a.1) (cap : n<10^21)
    (pos : 0 < (minRest12 v t.length ps).1) :
    (t.map (fun a => a.2-1)).sum ≤
      Nat.log lo (((10^21-1)/factValue pre)/(minRest12 v t.length ps).1) := by
  have shape (a) (ha : a∈t) := f.factors a (List.mem_append_right pre ha)
  have floorRad := OMA.WeirdTen.minRest_primes atlas (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => ⟨(shape a ha).1,floors a ha⟩)
  have mass := tail_mass (p:=lo) t (fun a ha => ⟨floors a ha,(shape a ha).2.2⟩)
  have val := f.value
  rw [factValue_append_factors] at val
  have bp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have room : factValue t ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le bp).mpr (by rw [Nat.mul_comm,val]; omega)
  exact Nat.le_log_of_pow_le floor ((Nat.le_div_iff_mul_le pos).mpr
    ((Nat.mul_le_mul_left _ floorRad).trans (mass.trans room)))

end OMA.WeirdTen.Window
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Narrow
private theorem scanE_at {g period k lo hi bits limit j : ℕ} {useResidue : Bool}
    (scan : scanE g period k lo hi bits useResidue limit = true)
    (hp : 0 < j) (hj : j ≤ limit) :
    (g*j)%4 ≠ 2 ∨ bits.testBit (g*j) = true ∨
      (useResidue = true ∧ residueOut period lo hi ((k*j)%period) = true) := by
  induction limit with
  | zero => omega
  | succ t ih =>
    simp only [scanE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at scan
    rcases eq_or_lt_of_le hj with he | hl
    · subst j
      rcases scan.1 with (bad | bit) | out
      · exact Or.inl bad
      · exact Or.inr (Or.inl bit)
      · exact Or.inr (Or.inr out)
    · exact ih scan.2 (by omega)

private theorem within_residue {m period lo hi r : ℕ} (hp : 0 < period)
    (hl : lo ≤ m) (hh : m ≤ hi) (hr : r = m%period) :
    residueOut period lo hi r = false := by
  subst r
  have hq : m%period + m/period*period = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have hmul : (m/period)*period ≤ hi - m%period := by omega
  have hdiv := (Nat.le_div_iff_mul_le hp).mpr hmul
  have hlast := Nat.mul_le_mul_right period hdiv
  simp only [residueOut, decide_eq_false_iff_not, not_or, not_lt]
  omega

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

/-- A branch closed by scanning all feasible excesses and their congruence classes
already has a subset-sum bit for the actual excess. -/
theorem closed_bits {b s m E lo : ℕ} {low : Replay.Low} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 78)
    (hmod : E % 4 = 2) (hm : 0 < E) (h : plain b s lo low = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 78/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have finish (k : ℕ) (u : Bool) (good : u = true → (x*k+1)%period = 0)
      (pass : scanE g period k lo hi low.bits u (78/g) = true) :
      low.bits.testBit E = true := by
    rcases scanE_at pass jpos jbound with excluded | bit | ⟨used, outside⟩
    · exact (excluded (hj ▸ hmod)).elim
    · simpa [hj] using bit
    · have eq := linear_branch_residue div' (good used)
      rw [within_residue pm hl maxm eq] at outside
      contradiction
  change (if period > hi/8 ∧ 1 < period then
    scanE g period (negInv x period) lo hi low.bits
      (decide ((x*negInv x period+1)%period = 0)) (78/g)
    else scanE g period 0 lo hi low.bits false (78/g)) = true at h
  split at h
  · exact finish (negInv x period) _ (fun checked => of_decide_eq_true checked) h
  · exact finish 0 false (by simp) h

private theorem valid_add {b d : ℕ} {s : Replay.Low} (h : Low.Valid b s)
    (fresh : d ∉ s.ds) (hd : d ∣ b) : Low.Valid b (addOne s d) := by
  unfold addOne
  split
  · exact ⟨(by
      intro z hz
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hz
      exact bitsSound_step_raw h.1 fresh z hz.2), List.nodup_cons.mpr ⟨fresh,h.2.1⟩,
      fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ hd) (h.2.2 j)⟩
  · exact h

private theorem valid_fold {b z : ℕ} (hz : 0 < z) (src : List ℕ) (state : Replay.Low)
    (h : Low.Valid b state) (nd : src.Nodup)
    (fresh : ∀ d ∈ src, d*z ∉ state.ds)
    (div : ∀ d ∈ src, d*z ∣ b) :
    Low.Valid b (src.foldl (fun acc d => addOne acc (d*z)) state) := by
  induction src generalizing state with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨dnot,dsnd⟩ := List.nodup_cons.mp nd
    apply ih (addOne state (d*z)) (valid_add h (fresh d (by simp)) (div d (by simp))) dsnd
    · intro j hj
      have old := fresh j (List.mem_cons_of_mem d hj)
      have neq : j*z ≠ d*z := fun h => dnot (Nat.eq_of_mul_eq_mul_right hz h ▸ hj)
      unfold addOne
      split
      · exact fun hmem => (List.mem_cons.mp hmem).elim neq old
      · exact old
    · exact fun j hj => div j (List.mem_cons_of_mem d hj)

theorem valid_stages {p b : ℕ} {base : Replay.Low} (hp : 0<p) (hpb : ¬ p∣b)
    (hv : Low.Valid b base) (e : ℕ) : Low.Valid (b * p^e) (stages p base e) := by
  induction e with
  | zero => simpa [stages] using hv
  | succ e ih =>
    rw [stages, addLayer]
    have lift : b * p^e ∣ b * p^(e+1) := Nat.mul_dvd_mul_left b
      (pow_dvd_pow p (by omega))
    apply valid_fold (Nat.pow_pos hp) base.ds _ (ih.mono lift) hv.2.1
    · intro d _ old
      exact next_layer_not_dvd hp hpb (ih.2.2 _ old)
    · intro d hd
      exact Nat.mul_dvd_mul (hv.2.2 d hd) dvd_rfl

theorem valid_extend {p b e : ℕ} {base : Replay.Low} (_hb : 0<b) (hp : p.Prime)
    (hpb : ¬p∣b) (hv : Low.Valid b base) : Low.Valid (b*p^e) (extend p e base) := by
  unfold extend
  split
  · exact hv.mono (dvd_mul_right ..)
  · exact valid_stages hp.pos hpb hv e

private theorem singles_bit {b s lo bits q E : ℕ} (de : s<2*b) (low : lo≤q) (cap : b*q<10^21)
    (le : E≤78) (md : E%4=2) (eq : E+(2*b-s)*q=s) (h : singles b s lo bits=true) :
    bits.testBit E=true := by
  have unit : 0<2*b-s := by omega
  have diff : s-E=(2*b-s)*q := by omega
  have comp : (s-E)/(2*b-s)=q := by rw [diff, Nat.mul_div_cancel_left _ unit]
  have mult : (s-E)%(2*b-s)=0 := by simp [diff]
  have idx : E/4 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have num : 4*(E/4)+2=E := by omega
  simp only [singles,List.all_eq_true] at h
  specialize h (E/4) idx
  rw [num] at h
  simp only [Bool.or_eq_true,decide_eq_true_eq,comp,mult] at h
  rcases h with h | h
  · exact h
  · omega

private theorem powers_bit {b s lo bits q e E : ℕ} (low : lo≤q) (cap : b*q^e<10^21)
    (le : E≤78) (md : E%4=2) (_pos : 0<E) (ee : 2≤e) (eb : e<49)
    (qe : q=s/(2*b-s)+1) (eq : s*geom q e = 2*(b*q^e)+E) (h : powers b s lo bits=true) :
    bits.testBit E=true := by
  have qp : 0 < q := by
    rw [qe]
    exact Nat.succ_pos _
  have bound2 := (Nat.mul_le_mul_left b (Nat.pow_le_pow_right qp ee)).trans_lt cap
  have ea : s*geom q e-2*(b*q^e)=E := by omega
  simp only [powers,←qe,not_lt_of_ge low,not_le_of_gt bound2,false_or,decide_false,
    Bool.false_or,List.all_eq_true] at h
  specialize h e (List.mem_range.mpr eb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,ea] at h
  rcases h with h | h
  · omega
  · exact h

private theorem deficient_of_sigma {b : ℕ} (h : sigma 1 b < 2*b) : b.Deficient := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change b.properDivisors.sum id+b < 2*b at h
  change b.properDivisors.sum id<b
  omega

theorem last_bit {n E lo q e : ℕ} {pre : List (ℕ×ℕ)} {u : Replay.Low}
    (f : Actual n (pre++[(q,e)])) (floor : lo≤q) (cap : n<10^21) (le : E≤78)
    (md : E%4=2) (pos : 0<E) (eq : sigma 1 n=2*n+E)
    (checked : last (factValue pre) (factSigma pre) lo u.bits = true) : u.bits.testBit E = true := by
  let b := factValue pre
  let s := factSigma pre
  have num : b*q^e=n := by simpa [b,factValue_append_factors,factValue] using f.value
  have sg : s*geom q e=2*(b*q^e)+E := by
    rw [num,←eq,f.sigma_eq,factSigma_append]
    simp [s,factSigma]
  have hp := f.factors (q,e) (List.mem_append_right _ (.head _))
  obtain ⟨vp,_,cop⟩ := factValid_append_split f.valid
  have sEq : sigma 1 b=s := sigmaFact pre vp
  have ex : e<49 := by
    have qp := hp.1.two_le
    have qo := hp.2.1
    have three : 3≤q := by rcases qo with ⟨k,hk⟩; omega
    by_contra! large
    have p := (Nat.pow_le_pow_left three 49).trans
      (Nat.pow_le_pow_right hp.1.pos large)
    have bpos := factValue_pos_of_valid vp
    have bd := p.trans (Nat.le_mul_of_pos_left (q^e) bpos)
    change 3^49≤b*q^e at bd
    rw [num] at bd
    norm_num at bd
    omega
  have deficient : s<2*b := f.deficientPrefix (by simp)
  have bp : b.Deficient := deficient_of_sigma (sEq ▸ deficient)
  have cp : b.Coprime q := by
    apply cop.of_dvd_right
    simp only [factValue,mul_one]
    exact dvd_pow_self q hp.2.2.ne'
  simp only [last,Bool.and_eq_true] at checked
  by_cases one : e=1
  · subst e
    rw [pow_one] at num
    have he : sigma 1 (b*q) = 2*(b*q)+E := by simpa only [num] using eq
    have hh := simple_last_equation hp.1 cp bp he
    rw [sEq] at hh
    exact singles_bit deficient floor (num ▸ cap) le md hh checked.1
  · have ee : 2≤e := by have := hp.2.2; omega
    have d1 := f.deficientPartial (u:=1) (by omega : 1<e)
    simp only [pow_one] at d1
    have ab : (b*q^e).Abundant := num ▸ f.abundant
    have qval := last_prime_of_deficient_prefix hp.1 cp bp (deficient_of_sigma d1) ab
    rw [sEq] at qval
    exact powers_bit floor (num ▸ cap) le md pos ee ex qval sg checked.2


end OMA.WeirdTen.Narrow
end

section
/- Guarded variant of the prime-atlas extraction from the existing eleven- and twelve-factor replay. -/
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve
namespace OMA.WeirdTen.Low
private theorem geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

private theorem powers12_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers12 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers12,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

private theorem exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

theorem guard_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {guard : Bool} {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primesGuard v tail.length (factValue pre) (factSigma pre) guard step ps = true) :
    (guard=true ∧ v≤p) ∨ ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change (cut12 _ _ (minRest12 v (tail.length+1) []).1 (minRest12 v (tail.length+1) []).2 || guard) = true at ok
    change cut12 _ _ (minRest12 v (tail.length+1) []).1 (minRest12 v (tail.length+1) []).2 = false at no
    simp only [no,Bool.false_or] at ok
    refine Or.inl ⟨ok,?_⟩
    by_contra! lt
    exact List.not_mem_nil (A.complete p fpd.1 lp lt)
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primesGuard,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine Or.inr ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

end OMA.WeirdTen.Low
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve OMA.WeirdEleven
namespace OMA.WeirdTen.Low

private theorem pair_ok {b s E p q : ℕ} (hs : 0<s) (pq : p≤q)
    (hsig : s*((p+1)*(q+1))=2*b*(p*q)+E) : badPair b s E (p*q) = false := by
  have z : (2*b*(p*q)+E)/s = (p+1)*(q+1) := by
    rw [←hsig,Nat.mul_div_cancel_left _ hs]
  have reduce : (p+1)*(q+1)-p*q-1 = p+q := by
    rw [show (p+1)*(q+1)=p*q+(p+q)+1 by ring]
    omega
  have qi : p+(q-p)=q := Nat.add_sub_of_le pq
  have de : (p+q)^2 = 4*(p*q)+(q-p)^2 := by
    conv_lhs => rw [←qi]
    conv_rhs => arg 1; rw [←qi]
    ring
  have sq : IsSquare ((p+q)^2-4*(p*q)) := by
    refine ⟨q-p,?_⟩
    rw [de, Nat.add_sub_cancel_left, pow_two]
  simp only [badPair,z,reduce,decide_eq_false_iff_not]
  exact not_or.mpr ⟨by rw [de]; omega,not_not_intro sq⟩

/-- The two exponents must both be one when the cube of their common lower
bound exceeds the largest feasible suffix product. -/
private theorem first_power {F p q a c hi : ℕ} (pp : 0<p) (qq : 0<q)
    (fp : F≤p) (fq : F≤q) (cc : 0<c) (h : p^a*q^c≤hi) (hj : hi<F^3) : a≤1 := by
  by_contra! aa
  have hpow := (Nat.pow_le_pow_left fp 2).trans (Nat.pow_le_pow_right pp aa)
  have hlow := fq.trans (show q≤q^c from
    by simpa only [pow_one] using Nat.pow_le_pow_right qq (show 1≤c by omega))
  have bound := (Nat.mul_le_mul hpow hlow).trans h
  exact (Nat.not_le_of_lt hj) (by simpa only [pow_succ] using bound)

private theorem congruence {x m j k period : ℕ} (d : period ∣ x*m+j)
    (checked : (x*k+1)%period=0) : k*j%period = m%period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have a := (ZMod.natCast_eq_zero_iff _ period).mpr d
  have b := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero checked)
  push_cast at a b ⊢
  linear_combination (k:ZMod period)*a - (m:ZMod period)*b

private theorem overflow_pair_bit {b s floor bits p q E : ℕ} (hb : 0<b) (hs : 0<s)
    (fp : floor≤p) (pq : p≤q) (hc : b*(p*q)<10^21) (le : E≤78) (md : E%4=2)
    (hsig : s*((p+1)*(q+1))=2*b*(p*q)+E) (ok : overflow b s floor bits=true) :
    bits.testBit E=true := by
  let g := (2*b).gcd s
  let per := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  let k := Replay.negInv x per
  let t := p*q
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g∣s := Nat.gcd_dvd_right _ _
  have gb : g∣2*b := Nat.gcd_dvd_left _ _
  have ds : s∣2*b*t+E := ⟨_,hsig.symm⟩
  have ge : g∣E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb t)).mpr (gs.trans ds)
  have d : per∣x*t+E/g := by
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [show g*per=s from Nat.mul_div_cancel' gs,Nat.mul_add,←Nat.mul_assoc,
      show g*x=2*b from Nat.mul_div_cancel' gb,Nat.mul_div_cancel' ge]
    exact ds
  have tlo : floor^2≤t := by simpa only [pow_two] using Nat.mul_le_mul fp (fp.trans pq)
  have thi : t≤hi := (Nat.le_div_iff_mul_le hb).2 (by simpa [t,Nat.mul_comm] using (show b*(p*q)≤10^21-1 by omega))
  change (decide (hi < floor^3 ∧ 0 < per ∧ hi/per < 128 ∧ (x*k+1)%per=0) && _) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,pp,_,inv⟩,all⟩ := ok
  have index : E/4 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have idx : 4*(E/4)+2=E := by omega
  specialize all (E/4) index
  rw [idx] at all
  change ((bits.testBit E || decide (E%g ≠ 0)) ||
    (List.range (hi/per+1)).all (fun j => decide ((k*(E/g))%per+per*j < floor^2 ∨
      hi < (k*(E/g))%per+per*j) || badPair b s E ((k*(E/g))%per+per*j))) = true at all
  simp only [Nat.mod_eq_zero_of_dvd ge,ne_eq,not_true_eq_false,decide_false,Bool.or_false,
    Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at all
  rcases all with bit | rest
  · exact bit
  · have jidx : t/per ∈ List.range (hi/per+1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right thi))
    specialize rest (t/per) jidx
    have res := congruence d inv
    have eq : k*(E/g)%per + per*(t/per) = t := by rw [res]; exact Nat.mod_add_div _ _
    rw [eq] at rest
    rcases rest with (lt | lt) | bad
    · exact (Nat.not_lt_of_ge tlo lt).elim
    · exact (Nat.not_lt_of_ge thi lt).elim
    · exact Bool.noConfusion (bad.symm.trans (pair_ok hs pq hsig))

theorem overflow_bit {n E fl p q a c : ℕ} {pre : List (ℕ×ℕ)} {u : Replay.Low}
    (f : Actual n (pre++[(p,a),(q,c)])) (fp : fl≤p) (cap : n<10^21) (le : E≤78)
    (md : E%4=2) (eq : sigma 1 n=2*n+E)
    (h : overflow (factValue pre) (factSigma pre) fl u.bits=true) : u.bits.testBit E=true := by
  let b := factValue pre
  let s := factSigma pre
  let hi := (10^21-1)/b
  have vp := (factValid_append_split f.valid).1
  have bp : 0<b := factValue_pos_of_valid vp
  have sp : 0<s := by
    change 0<factSigma pre
    rw [←sigmaFact pre vp]
    exact sigma_pos 1 _ bp.ne'
  have hp := f.factors (p,a) (List.mem_append_right _ (by simp))
  have hq := f.factors (q,c) (List.mem_append_right _ (by simp))
  have pq : p<q := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1 (q,c) (by simp)
  have num : b*(p^a*q^c)=n := by simpa [b,factValue_append_factors,factValue] using f.value
  have lim : p^a*q^c≤hi := (Nat.le_div_iff_mul_le bp).2 (by rw [Nat.mul_comm,num]; omega)
  have cc : hi<fl^3 := by
    change (decide (hi < fl^3 ∧ _ ∧ _ ∧ _) && _) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  have exA := first_power hp.1.pos hq.1.pos fp (fp.trans pq.le) hq.2.2 lim cc
  have exC := first_power hq.1.pos hp.1.pos (fp.trans pq.le) fp hp.2.2
    (by simpa only [Nat.mul_comm] using lim) cc
  have A : a=1 := by have := hp.2.2; omega
  have C : c=1 := by have := hq.2.2; omega
  subst a c
  simp only [pow_one] at num
  apply overflow_pair_bit bp sp fp pq.le (num ▸ cap) le md _ h
  rw [Nat.mul_assoc 2 b (p*q),num,←eq,f.sigma_eq,factSigma_append]
  simp [s,factSigma,geom,Finset.sum_range_succ,Nat.add_comm]

end OMA.WeirdTen.Low
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve

namespace OMA.WeirdEleven

def ClosedBitsSound : Prop :=
  ∀ {b s m E lo : ℕ} {low : Replay.Low},
    0 < b → 0 < s → (s ∣ 2 * b * m + E) → lo ≤ m → b * m < 10^21 →
    E ≤ 390 → E % 4 = 2 → 0 < E →
    Replay.closed b s lo low = true → low.bits.testBit E = true

private theorem close_prefix (sound : ClosedBitsSound) {n E lo v : ℕ} {pre tail : List (ℕ×ℕ)}
    {low : Replay.Low} {ps : List ℕ} (cap : n<10^21) (small : E≤390)
    (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n = 2*n+E)
    (f : Actual n (pre++tail)) (ne : tail≠[]) (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : Replay.closed (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1 low = true) :
    n.Pseudoperfect := by
  obtain ⟨hp,ht,hc⟩ := factValid_append_split f.valid
  have bp := factValue_pos_of_valid hp
  have sp : 0<factSigma pre := (sigmaFact pre hp) ▸ sigma_pos 1 _ bp.ne'
  have val := f.value
  rw [factValue_append_factors] at val
  have sg := f.sigma_eq
  rw [factSigma_append] at sg
  have dv : factSigma pre ∣ 2*(factValue pre)*(factValue tail)+E := by
    rw [Nat.mul_assoc, val, ← eqn, sg]
    exact dvd_mul_right _ _
  have bit := sound bp sp dv (f.minRest_le atlas floor floors) (val ▸ cap) small modfour pos ok
  have mp := factValue_one_lt_of_nonempty ht
    (fun a ha => (f.factors a (List.mem_append_right pre ha)).2.2) ne
  exact vec.pseudo bp ⟨_,val.symm⟩ (val ▸ (by simpa using Nat.mul_lt_mul_of_pos_left mp bp)) eqn bit

/-- Every branch reached by the canonical prime factorization is visited by the
checker. A final true node gives a divisor subset witnessing pseudoperfectness. -/
theorem replay_sound (sound : ClosedBitsSound) {n E v : ℕ} (cap : n<10^21)
    (small : E≤390) (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n = 2*n+E)
    (r : ℕ) {pre tail : List (ℕ×ℕ)} {lo : ℕ} {low : Replay.Low} {ps : List ℕ}
    (len : tail.length=r) (f : Actual n (pre++tail))
    (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : Replay.replay v r (factValue pre) (factSigma pre) low ps = true) :
    n.Pseudoperfect := by
  induction r generalizing pre tail lo low ps with
  | zero => simp [Replay.replay] at ok
  | succ r ih =>
    have ne : tail ≠ [] := by rintro rfl; simp at len
    have no := f.cut12_false cap atlas floor floors
    rw [len] at no
    simp only [Replay.replay, no, Bool.false_or] at ok
    split at ok
    · rename_i closed
      exact close_prefix sound cap small modfour pos eqn f ne vec atlas floor floors (len ▸ closed)
    · cases r with
      | zero => simp at ok
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ok
        cases tail with
        | nil => contradiction
        | cons a t =>
          obtain ⟨p,e⟩ := a
          have len' : t.length=j+1 := by simpa using len
          have ne' : t≠[] := by rintro rfl; simp at len'
          rw [← len'] at ok
          obtain ⟨post,atlas',check⟩ := f.primes12_extract cap ne' atlas floor (floors (p,e) (.head _)) ok
          let pre' := pre++[(p,e)]
          have f' : Actual n (pre'++t) := by simpa [pre'] using f
          obtain ⟨vp, vt, cop⟩ := factValid_append_split f.valid
          have hp := f.factors (p,e) (List.mem_append_right pre (.head _))
          have pd : p ∣ factValue ((p,e)::t) :=
            (dvd_pow_self p hp.2.2.ne').trans (dvd_mul_right ..)
          have fresh := hp.1.coprime_iff_not_dvd.mp (cop.of_dvd_right pd).symm
          have next := Replay.Low.valid_extend (e:=e) (factValue_pos_of_valid vp) hp.1 fresh vec
          have larger := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
          refine ih (low := Replay.Low.extend p e low) len' f' ?_ atlas'
            (by have := hp.1.two_le; omega) (fun a ha => larger a ha) ?_
          · simpa [pre',factValue_append_factors,factValue] using next
          · simpa [pre',factValue_append_factors,factSigma_append,factValue,factSigma,len'] using check

end OMA.WeirdEleven
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Rapid
open OMA.WeirdTen.Narrow (last_bit valid_extend extend)
open OMA.WeirdTen.Low (guard_extract overflow_bit)
private theorem within_residue {m period lo hi r : ℕ} (hp : 0 < period)
    (hl : lo ≤ m) (hh : m ≤ hi) (hr : r = m%period) :
    residueOut period lo hi r = false := by
  subst r
  have hq : m%period + m/period*period = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have hmul : (m/period)*period ≤ hi - m%period := by omega
  have hdiv := (Nat.le_div_iff_mul_le hp).mpr hmul
  have hlast := Nat.mul_le_mul_right period hdiv
  simp only [residueOut, decide_eq_false_iff_not, not_or, not_lt]
  omega

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

/-- A branch closed by scanning all feasible excesses and their congruence classes
already has a subset-sum bit for the actual excess. -/
theorem closed_bits {b s m E lo : ℕ} {low : Replay.Low} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 78)
    (hmod : E % 4 = 2) (hm : 0 < E) (h : closed b s lo low = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 78/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have gu : g ≤ 78 := (Nat.le_mul_of_pos_right g jpos).trans (hj ▸ hE)
  obtain ⟨hits,mem⟩ := gate_hits hg gu jbound (hj ▸ hmod)
  have bits_at (z : ℕ) (hz : z &&& (gate g).mask = (gate g).mask) :
      z.testBit (g*j) = true := by
    have h' := congrArg (fun n : ℕ => n.testBit (g*j)) hz
    simpa only [Nat.testBit_and,hits,Bool.and_true] using h'
  unfold closed at h
  change (if 78 < g then _ else _) = true at h
  rw [if_neg (by omega : ¬78 < g)] at h
  dsimp only at h
  split at h
  · rename_i covered
    exact hj ▸ bits_at low.bits (beq_iff_eq.mp covered)
  · split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hinv,passed⟩ := h
      let k := inverse x period
      have good : (x*k+1)%period=0 := hinv
      have actual := linear_branch_residue div' good
      split at passed
      · rename_i cover
        by_cases one : j=1
        · subst j
          simp only [mul_one] at actual
          have no := within_residue pm hl maxm actual
          change residueOut period lo hi (k%period)=true at passed
          simp_all
        · have b' := bits_at (low.bits ||| (1 <<< g)) (beq_iff_eq.mp cover)
          have diff : g ≠ g*j := by
            have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 1<j) hg
            simpa using hlt.ne
          rw [hj]
          simpa [Nat.testBit_or,Nat.shiftLeft_eq,diff] using b'
      · have got := List.all_eq_true.mp passed j mem
        have no := within_residue pm hl maxm actual
        change (low.bits.testBit (g*j) || residueOut period lo hi ((k*j)%period)) = true at got
        simpa only [no,Bool.or_false,hj] using got
    · contradiction

private theorem close_prefix {n E lo v : ℕ} {pre tail : List (ℕ×ℕ)}
    {low : Replay.Low} {ps : List ℕ} (cap : n<10^21) (small : E≤78)
    (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n = 2*n+E)
    (f : Actual n (pre++tail)) (ne : tail≠[]) (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : closed (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1 low = true) :
    n.Pseudoperfect := by
  obtain ⟨hp,ht,hc⟩ := factValid_append_split f.valid
  have bp := factValue_pos_of_valid hp
  have sp : 0<factSigma pre := (sigmaFact pre hp) ▸ sigma_pos 1 _ bp.ne'
  have val := f.value
  rw [factValue_append_factors] at val
  have sg := f.sigma_eq
  rw [factSigma_append] at sg
  have dv : factSigma pre ∣ 2*(factValue pre)*(factValue tail)+E := by
    rw [Nat.mul_assoc, val, ← eqn, sg]
    exact dvd_mul_right _ _
  have bit := closed_bits bp sp dv (f.minRest_le atlas floor floors) (val ▸ cap) small modfour pos ok
  have mp := factValue_one_lt_of_nonempty ht
    (fun a ha => (f.factors a (List.mem_append_right pre ha)).2.2) ne
  exact vec.pseudo bp ⟨_,val.symm⟩ (val ▸ (by simpa using Nat.mul_lt_mul_of_pos_left mp bp)) eqn bit

private theorem bit_gives_pseudo {n E : ℕ} {pre tail : List (ℕ×ℕ)} {low : Replay.Low}
    (f : Actual n (pre++tail)) (ne : tail≠[]) (vec : Replay.Low.Valid (factValue pre) low)
    (eqn : sigma 1 n=2*n+E) (bit : low.bits.testBit E=true) : n.Pseudoperfect := by
  obtain ⟨hp,ht,_⟩ := factValid_append_split f.valid
  have bp := factValue_pos_of_valid hp
  have val := f.value
  rw [factValue_append_factors] at val
  have mp := factValue_one_lt_of_nonempty ht
    (fun a ha => (f.factors a (List.mem_append_right pre ha)).2.2) ne
  exact vec.pseudo bp ⟨_,val.symm⟩ (val ▸ (by simpa using Nat.mul_lt_mul_of_pos_left mp bp)) eqn bit

theorem run_sound {n E v : ℕ} (cap : n<10^21) (small : E≤78)
    (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n=2*n+E)
    (r : ℕ) {pre tail : List (ℕ×ℕ)} {lo : ℕ} {low : Replay.Low} {ps : List ℕ}
    (len : tail.length=r) (f : Actual n (pre++tail))
    (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : run v r (factValue pre) (factSigma pre) low ps = true) : n.Pseudoperfect := by
  induction r generalizing pre tail lo low ps with
  | zero => simp [run] at ok
  | succ r ih =>
    have ne : tail≠[] := by rintro rfl; simp at len
    have no := f.cut12_false cap atlas floor floors
    rw [len] at no
    simp only [run, no,Bool.false_or] at ok
    split at ok
    · rename_i closed
      exact close_prefix cap small modfour pos eqn f ne vec atlas floor floors (len ▸ closed)
    · by_cases zero : r=0
      · subst r
        simp only [if_true] at ok
        obtain ⟨⟨q,e⟩,rfl⟩ := List.length_eq_one_iff.mp len
        have bound : (minRest12 v 1 ps).1≤q := by
          have prime := (f.factors (q,e) (List.mem_append_right pre (.head _))).1
          have lq := floors (q,e) (.head _)
          cases ps with
          | nil =>
            change v^1≤q
            rw [pow_one]
            by_contra! lt
            exact List.not_mem_nil (atlas.complete q prime lq lt)
          | cons p ps => simpa [minRest12] using atlas.head_le prime lq
        apply bit_gives_pseudo f ne vec eqn
        exact last_bit f bound cap (by omega) modfour pos eqn ok
      · simp only [if_neg zero] at ok
        cases tail with
        | nil => contradiction
        | cons a t =>
          obtain ⟨p,e⟩ := a
          have tlen : t.length=r := by simpa using len
          have nt : t≠[] := by rintro rfl; simp_all
          let step := fun p e x y post => run v r x y (extend p e low) post
          have finish (post : List ℕ) (a' : Atlas (p+1) v post)
              (check : step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true) :
              n.Pseudoperfect := by
            let pre' := pre++[(p,e)]
            have f' : Actual n (pre'++t) := by simpa [pre'] using f
            obtain ⟨vp, _, cop⟩ := factValid_append_split f.valid
            have hp := f.factors (p,e) (List.mem_append_right pre (.head _))
            have pd : p ∣ factValue ((p,e)::t) :=
              (dvd_pow_self p hp.2.2.ne').trans (dvd_mul_right ..)
            have fresh := hp.1.coprime_iff_not_dvd.mp (cop.of_dvd_right pd).symm
            have next := valid_extend (e:=e) (factValue_pos_of_valid vp) hp.1 fresh vec
            have larger := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            refine ih (low:=extend p e low) tlen f' ?_ a'
              (by have := hp.1.two_le; omega) (fun a ha => larger a ha) ?_
            · simpa [pre',factValue_append_factors,factValue] using next
            · simpa [pre',step,factValue_append_factors,factSigma_append,factValue,factSigma] using check
          by_cases one : r=1
          · simp only [if_pos one] at ok
            have ts : t.length=1 := tlen.trans one
            rw [←ts] at ok
            rcases guard_extract f cap nt atlas floor (floors _ (.head _)) ok with outside | inner
            · obtain ⟨⟨q,c⟩,rfl⟩ := List.length_eq_one_iff.mp ts
              exact bit_gives_pseudo f ne vec eqn (overflow_bit f outside.2 cap small modfour eqn outside.1)
            · obtain ⟨post,atls,ch⟩ := inner
              exact finish post atls ch
          · simp only [if_neg one] at ok
            rw [←tlen] at ok
            obtain ⟨post,atls,ch⟩ := f.primes12_extract cap nt atlas floor (floors _ (.head _)) ok
            exact finish post atls (by simpa [step,tlen] using ch)


end OMA.WeirdTen.Rapid
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Combo
open OMA.WeirdTen.Narrow (last_bit valid_extend extend)
open OMA.WeirdTen.Low (guard_extract overflow_bit)

private theorem headAtlas {lo v : ℕ} {ps : List ℕ} (h : Atlas lo v ps) :
    lo ≤ ps.headD v ∧ Atlas (ps.headD v) v ps := by
  cases ps with
  | nil =>
    change lo ≤ v ∧ Atlas v v []
    exact ⟨h.le_sentinel, le_refl _, fun q _ hq hlt => (Nat.not_lt_of_ge hq hlt).elim, h.sorted, by simp⟩
  | cons p t =>
    have pb := h.bounds p (.head _)
    refine ⟨pb.1, pb.2.le, fun q prime hq => h.complete q prime (pb.1.trans hq), h.sorted, ?_⟩
    intro q hq
    refine ⟨?_, (h.bounds q hq).2⟩
    rcases List.mem_cons.mp hq with rfl | ht
    · exact le_refl _
    · exact ((List.pairwise_cons.mp h.sorted).1 q ht).le

private theorem branch_bits {test : Test} (htest : Sound test)
    {n E lo v : ℕ} {pre tail : List (ℕ×ℕ)} {low : Replay.Low} {ps : List ℕ}
    (cap : n<10^21) (small : E≤78) (modfour : E%4=2) (pos : 0<E)
    (eqn : sigma 1 n=2*n+E) (f : Actual n (pre++tail)) (ne : tail≠[])
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : (Rapid.closed (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1 low ||
      OMA.WeirdMean.cut78 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
        ((10^21-1)/factValue pre) tail.length ||
      (decide (0 < (minRest12 v tail.length ps).1) &&
        window test tail.length (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
          (ps.headD v) low)) = true) : low.bits.testBit E = true := by
  have valid := (factValid_append_split f.valid).1
  have bp := factValue_pos_of_valid valid
  have sp : 0 < factSigma pre := (sigmaFact pre valid) ▸ sigma_pos 1 _ bp.ne'
  have val := f.value
  rw [factValue_append_factors] at val
  have room : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le bp).mpr (by rw [Nat.mul_comm, val]; omega)
  have scale : factSigma pre * factSigma tail = 2 * factValue pre * factValue tail + E := by
    rw [Nat.mul_assoc,val,← eqn,f.sigma_eq,factSigma_append]
  have lb := f.minRest_le atlas floor floors
  have shape (a) (ha : a∈tail) := f.factors a (List.mem_append_right pre ha)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (plain | mean) | ⟨positive,win⟩
  · have dvd : factSigma pre ∣ 2 * factValue pre * factValue tail + E :=
      ⟨_,scale.symm⟩
    exact Rapid.closed_bits bp sp dvd lb (val ▸ cap) small modfour pos plain
  · exact (OMA.WeirdMean.cut78_sound tail (fun a ha => ⟨(shape a ha).1.pos,(shape a ha).2.2⟩)
      (f.deficientPrefix ne).le small lb room mean scale).elim
  · obtain ⟨head,atlas'⟩ := headAtlas atlas
    have atHead (a) (ha : a∈tail) := atlas.head_le (shape a ha).1 (floors a ha)
    have expBound := Window.budget f atlas' (floor.trans head) atHead cap positive
    have dv := suffix_modulus f atlas' (floor.trans head) atHead cap eqn positive
    have good := htest _ _ tail (fun a ha => ⟨(shape a ha).1,atHead a ha,(shape a ha).2.2⟩) expBound
    have quotient : (2 * factValue pre * factValue tail + E) / factSigma pre = factSigma tail := by
      rw [← scale, Nat.mul_div_cancel_left _ sp]
    unfold window at win
    apply Window.cut_bits bp (Nat.mul_pos sp (Nat.two_pow_pos _)) dv lb (val ▸ cap) small modfour pos _ win
    simpa only [quotient] using good

private theorem bit_gives_pseudo {n E : ℕ} {pre tail : List (ℕ×ℕ)} {low : Replay.Low}
    (f : Actual n (pre++tail)) (ne : tail≠[]) (vec : Replay.Low.Valid (factValue pre) low)
    (eqn : sigma 1 n=2*n+E) (bit : low.bits.testBit E=true) : n.Pseudoperfect := by
  obtain ⟨hp,ht,_⟩ := factValid_append_split f.valid
  have bp := factValue_pos_of_valid hp
  have val := f.value
  rw [factValue_append_factors] at val
  have mp := factValue_one_lt_of_nonempty ht
    (fun a ha => (f.factors a (List.mem_append_right pre ha)).2.2) ne
  exact vec.pseudo bp ⟨_,val.symm⟩ (val ▸ (by simpa using Nat.mul_lt_mul_of_pos_left mp bp)) eqn bit

theorem run_sound {test : Test} (htest : Sound test) {n E v : ℕ} (cap : n<10^21) (small : E≤78)
    (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n=2*n+E)
    (r : ℕ) {pre tail : List (ℕ×ℕ)} {lo : ℕ} {low : Replay.Low} {ps : List ℕ}
    (len : tail.length=r) (f : Actual n (pre++tail))
    (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : run test v r (factValue pre) (factSigma pre) low ps = true) : n.Pseudoperfect := by
  induction r generalizing pre tail lo low ps with
  | zero => simp [run] at ok
  | succ r ih =>
    have ne : tail≠[] := by rintro rfl; simp at len
    have no := f.cut12_false cap atlas floor floors
    rw [len] at no
    simp only [run, no,Bool.false_or] at ok
    split at ok
    · rename_i closed
      apply bit_gives_pseudo f ne vec eqn
      exact branch_bits htest cap small modfour pos eqn f ne atlas floor floors (len ▸ closed)
    · by_cases zero : r=0
      · subst r
        simp only [if_true] at ok
        obtain ⟨⟨q,e⟩,rfl⟩ := List.length_eq_one_iff.mp len
        have bound : (minRest12 v 1 ps).1≤q := by
          have prime := (f.factors (q,e) (List.mem_append_right pre (.head _))).1
          have lq := floors (q,e) (.head _)
          cases ps with
          | nil =>
            change v^1≤q
            rw [pow_one]
            by_contra! lt
            exact List.not_mem_nil (atlas.complete q prime lq lt)
          | cons p ps => simpa [minRest12] using atlas.head_le prime lq
        apply bit_gives_pseudo f ne vec eqn
        exact last_bit f bound cap (by omega) modfour pos eqn ok
      · simp only [if_neg zero] at ok
        cases tail with
        | nil => contradiction
        | cons a t =>
          obtain ⟨p,e⟩ := a
          have tlen : t.length=r := by simpa using len
          have nt : t≠[] := by rintro rfl; simp_all
          let step := fun p e x y post => run test v r x y (extend p e low) post
          have finish (post : List ℕ) (a' : Atlas (p+1) v post)
              (check : step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true) :
              n.Pseudoperfect := by
            let pre' := pre++[(p,e)]
            have f' : Actual n (pre'++t) := by simpa [pre'] using f
            obtain ⟨vp, _, cop⟩ := factValid_append_split f.valid
            have hp := f.factors (p,e) (List.mem_append_right pre (.head _))
            have pd : p ∣ factValue ((p,e)::t) :=
              (dvd_pow_self p hp.2.2.ne').trans (dvd_mul_right ..)
            have fresh := hp.1.coprime_iff_not_dvd.mp (cop.of_dvd_right pd).symm
            have next := valid_extend (e:=e) (factValue_pos_of_valid vp) hp.1 fresh vec
            have larger := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            refine ih (low:=extend p e low) tlen f' ?_ a'
              (by have := hp.1.two_le; omega) (fun a ha => larger a ha) ?_
            · simpa [pre',factValue_append_factors,factValue] using next
            · simpa [pre',step,factValue_append_factors,factSigma_append,factValue,factSigma] using check
          by_cases one : r=1
          · simp only [if_pos one] at ok
            have ts : t.length=1 := tlen.trans one
            rw [←ts] at ok
            rcases guard_extract f cap nt atlas floor (floors _ (.head _)) ok with outside | inner
            · obtain ⟨⟨q,c⟩,rfl⟩ := List.length_eq_one_iff.mp ts
              exact bit_gives_pseudo f ne vec eqn (overflow_bit f outside.2 cap small modfour eqn outside.1)
            · obtain ⟨post,atls,ch⟩ := inner
              exact finish post atls ch
          · simp only [if_neg one] at ok
            rw [←tlen] at ok
            obtain ⟨post,atls,ch⟩ := f.primes12_extract cap nt atlas floor (floors _ (.head _)) ok
            exact finish post atls (by simpa [step,tlen] using ch)


end OMA.WeirdTen.Combo
end

section
namespace OMA.WeirdTen.PairTab

def geomFast (p : Nat) : Nat → Nat
  | 0 => 1
  | e+1 => geomFast p e*p + 1

def mapped (M pow geo i : Nat) : Nat :=
  ((i/M)*pow%M)*M + (i%M)*geo%M

def imageOK (M pow geo before after : Nat) : Bool :=
  (List.range (M*M)).all fun i =>
    !(before.testBit i) || after.testBit (mapped M pow geo i)

def rowOK (M r v : Nat) : Bool :=
  let after := table M (r+1) v
  (List.range M).all fun a =>
    !(a.gcd M == 1) || (List.range (v+1)).all fun j =>
      imageOK M (a^(j+1)%M) (geomFast a (j+1)%M) (table M r (v-j)) after

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdTen.PairTab

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_0 : (List.range 7).all (rowOK 9 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_1 : (List.range 7).all (rowOK 9 1) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_2 : (List.range 7).all (rowOK 9 2) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_3 : (List.range 7).all (rowOK 9 3) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_4 : (List.range 7).all (rowOK 9 4) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_5 : (List.range 7).all (rowOK 9 5) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_6 : (List.range 7).all (rowOK 9 6) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_7 : (List.range 7).all (rowOK 9 7) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_8 : (List.range 7).all (rowOK 9 8) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_9_9 : (List.range 7).all (rowOK 9 9) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_0 : (List.range 7).all (rowOK 16 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_1 : (List.range 7).all (rowOK 16 1) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_2 : (List.range 7).all (rowOK 16 2) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_3 : (List.range 7).all (rowOK 16 3) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_4 : (List.range 7).all (rowOK 16 4) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_5 : (List.range 7).all (rowOK 16 5) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_6 : (List.range 7).all (rowOK 16 6) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_7 : (List.range 7).all (rowOK 16 7) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_8 : (List.range 7).all (rowOK 16 8) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_16_9 : (List.range 7).all (rowOK 16 9) = true := by decide +kernel

end OMA.WeirdTen.PairTab
end

section
open OMA.WeirdSeven
namespace OMA.WeirdTen.PairTab

theorem geomFast_eq (p e : ℕ) : geomFast p e = geom p e := by
  induction e with
  | zero => simp [geom,geomFast]
  | succ e ih =>
    rw [geomFast,ih]
    symm
    unfold geom
    rw [geom_sum_succ,Nat.mul_comm p]

theorem rowOK_step {M r v a j x y : ℕ} (hM : 0<M) (h : rowOK M r v = true) (ha : a<M)
    (unit : a.Coprime M) (hj : j≤v) (hx : x<M) (hy : y<M)
    (inside : (table M r (v-j)).testBit (x*M+y)=true) :
    (table M (r+1) v).testBit (((x*(a^(j+1)%M))%M)*M + y*(geom a (j+1)%M)%M)=true := by
  unfold rowOK at h
  have h1 : _ := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  change ((!(a.gcd M == 1)) || _) = true at h1
  have gcd : a.gcd M=1 := unit
  simp only [gcd,beq_self_eq_true,Bool.not_true,Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  have bound : x*M+y < M*M := by
    calc
      x*M+y < x*M+M := by omega
      _ = (x+1)*M := by ring
      _ ≤ M*M := Nat.mul_le_mul_right M (by omega)
  unfold imageOK at h2
  have h3 : _ := List.all_eq_true.mp h2 _ (List.mem_range.mpr bound)
  change (!(table M r (v-j)).testBit (x*M+y) || (table M (r+1) v).testBit (mapped M _ _ (x*M+y))) = true at h3
  have div : (x*M+y)/M=x := by
    rw [Nat.mul_comm x M,Nat.mul_add_div hM,Nat.div_eq_of_lt hy,Nat.add_zero]
  have mod' : (x*M+y)%M=y := by simp [Nat.add_mod,Nat.mod_eq_of_lt hy]
  simpa only [inside,Bool.not_true,Bool.false_or,mapped,div,mod',geomFast_eq] using h3

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdTen.PairTab











private theorem rows_9 (r v : ℕ) (hr : r<10) (hv : v≤6) : rowOK 9 r v = true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  interval_cases r
  · exact List.all_eq_true.mp row_9_0 v mem
  · exact List.all_eq_true.mp row_9_1 v mem
  · exact List.all_eq_true.mp row_9_2 v mem
  · exact List.all_eq_true.mp row_9_3 v mem
  · exact List.all_eq_true.mp row_9_4 v mem
  · exact List.all_eq_true.mp row_9_5 v mem
  · exact List.all_eq_true.mp row_9_6 v mem
  · exact List.all_eq_true.mp row_9_7 v mem
  · exact List.all_eq_true.mp row_9_8 v mem
  · exact List.all_eq_true.mp row_9_9 v mem











private theorem rows_16 (r v : ℕ) (hr : r<10) (hv : v≤6) : rowOK 16 r v = true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  interval_cases r
  · exact List.all_eq_true.mp row_16_0 v mem
  · exact List.all_eq_true.mp row_16_1 v mem
  · exact List.all_eq_true.mp row_16_2 v mem
  · exact List.all_eq_true.mp row_16_3 v mem
  · exact List.all_eq_true.mp row_16_4 v mem
  · exact List.all_eq_true.mp row_16_5 v mem
  · exact List.all_eq_true.mp row_16_6 v mem
  · exact List.all_eq_true.mp row_16_7 v mem
  · exact List.all_eq_true.mp row_16_8 v mem
  · exact List.all_eq_true.mp row_16_9 v mem

theorem rows_checked {M r v : ℕ} (hm : M=9 ∨ M=16) (hr : r<10) (hv : v≤6) : rowOK M r v=true := by
  rcases hm with rfl | rfl
  · exact rows_9 r v hr hv
  · exact rows_16 r v hr hv

private theorem initial_checked_9 : (List.range 7).all (fun v => (table 9 0 v).testBit 10)=true := by decide +kernel
private theorem initial_checked_16 : (List.range 7).all (fun v => (table 16 0 v).testBit 17)=true := by decide +kernel

theorem initial_checked {M v : ℕ} (hm : M=9 ∨ M=16) (hv : v≤6) :
    (table M 0 v).testBit ((1%M)*M+1%M)=true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  rcases hm with rfl | rfl
  · exact List.all_eq_true.mp initial_checked_9 v mem
  · exact List.all_eq_true.mp initial_checked_16 v mem

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdPair
open OMA.WeirdSeven

private theorem geom_step (q e : ℕ) : geom q (e+1)=geom q e+q^(e+1) := by
  exact Finset.sum_range_succ (fun j => q^j) (e+1)

theorem geom_mod (q M e : ℕ) : geom (q%M) e % M = geom q e % M := by
  change geom (q%M) e ≡ geom q e [MOD M]
  induction e with
  | zero => simp [geom]; rfl
  | succ e ih =>
    rw [geom_step,geom_step]
    exact ih.add ((Nat.mod_modEq q M).pow _)

theorem coprime_mod {q M : ℕ} (hp : q.Prime) (lt : M<q) (pos : 0<M) :
    (q%M).Coprime M := by
  change (q%M).gcd M=1
  rw [←Nat.gcd_rec M q,Nat.gcd_comm M q]
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)

end OMA.WeirdPair
end

section
open OMA.WeirdSeven
namespace OMA.WeirdTen.PairTab

private theorem tail_test {M : ℕ} (hm : M=9 ∨ M=16) (fs : List (ℕ×ℕ)) (v : ℕ)
    (hf : ∀ a∈fs, a.1.Prime ∧ M<a.1 ∧ 0<a.2)
    (hv : (fs.map (fun a => a.2-1)).sum≤v) (rows : fs.length≤10) (budget : v≤6) :
    (table M fs.length v).testBit ((factValue fs%M)*M+factSigma fs%M)=true := by
  have mp : 0<M := by rcases hm with rfl | rfl <;> decide
  induction fs generalizing v with
  | nil => exact initial_checked hm budget
  | cons a fs ih =>
    rcases a with ⟨p,e⟩
    obtain ⟨prime,large,hpos⟩ := hf (p,e) (.head _)
    let j := e-1
    have eq : e=j+1 := by dsimp [j]; omega
    have sz : j + (fs.map (fun a => a.2-1)).sum ≤ v := hv
    have jv : j≤v := by omega
    have rlt : fs.length<10 := by simp only [List.length_cons] at rows; omega
    have hsub := ih (v-j) (fun a ha => hf a (.tail _ ha)) (by omega) rlt.le (by omega)
    have x := rowOK_step mp (rows_checked hm rlt budget) (Nat.mod_lt p mp)
      (OMA.WeirdPair.coprime_mod prime large mp) jv (Nat.mod_lt (factValue fs) mp)
      (Nat.mod_lt (factSigma fs) mp) hsub
    have power : (p%M)^(j+1)%M=p^e%M := by
      rw [←eq]
      exact (Nat.pow_mod p e M).symm
    have geo : geom (p%M) (j+1)%M=geom p e%M := by rw [←eq,OMA.WeirdPair.geom_mod]
    rw [power,geo, ←Nat.mul_mod, ←Nat.mul_mod] at x
    simpa only [factValue,factSigma,List.length_cons,Nat.mul_comm (factValue fs),
      Nat.mul_comm (factSigma fs)] using x

theorem allowed_actual (M v : ℕ) (fs : List (ℕ×ℕ)) (hm : M=9 ∨ M=16)
    (hf : ∀ a∈fs, a.1.Prime ∧ M<a.1 ∧ 0<a.2)
    (hv : (fs.map (fun a => a.2-1)).sum≤v) :
    allowed M fs.length v (factValue fs) (factSigma fs)=true := by
  by_cases hor : 10<fs.length ∨ 6<v
  · simp [allowed,hor]
  · simp only [allowed,hor,decide_false,Bool.false_or]
    exact tail_test hm fs v hf hv (by omega) (by omega)
end OMA.WeirdTen.PairTab
end

section
/- The two modular tests contain every tail that occurs in the ordered prime factorization. -/
namespace OMA.WeirdTen.Window

theorem pairTests_sound : Combo.Sound pairTests := by
  intro floor extra tail factors mass
  simp only [pairTests,Bool.and_eq_true]
  constructor
  · split
    · rename_i h
      exact PairTab.allowed_actual 9 extra tail (Or.inl rfl) (fun a ha =>
        ⟨(factors a ha).1,h.trans_le (factors a ha).2.1,(factors a ha).2.2⟩) mass
    · rfl
  · split
    · rename_i h
      exact PairTab.allowed_actual 16 extra tail (Or.inr rfl) (fun a ha =>
        ⟨(factors a ha).1,h.trans_le (factors a ha).2.1,(factors a ha).2.2⟩) mass
    · rfl

end OMA.WeirdTen.Window
end

section
open Finset ArithmeticFunction

namespace OMA.WeirdEleven

private def initialOddPrimes (k : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun p => p.Prime ∧ p % 2 = 1

private theorem primorial_floor {k : ℕ} (hk : 0 < k) (t : Finset ℕ)
    (h : ∀ p ∈ t, p.Prime ∧ p % 2 = 1)
    (hc : (initialOddPrimes k).card ≤ t.card) :
    (initialOddPrimes k).prod id ≤ t.prod id := by
  let s := initialOddPrimes k
  have small : ∀ p ∈ s \ t, p ≤ k := by
    intro p hp
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
  have large : ∀ p ∈ t \ s, k ≤ p := by
    intro p hp
    obtain ⟨pt, ps⟩ := mem_sdiff.mp hp
    by_contra! short
    exact ps (mem_filter.mpr ⟨mem_range.mpr (by omega),h p pt⟩)
  have sizes : (s \ t).card ≤ (t \ s).card := by
    have h1 := card_sdiff_add_card_inter s t
    have h2 := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at h2
    change s.card ≤ t.card at hc
    omega
  have hdiff := ((s \ t).prod_le_pow_card id k small).trans
    ((Nat.pow_le_pow_right hk sizes).trans ((t \ s).pow_card_le_prod id k large))
  change s.prod id ≤ t.prod id
  rw [← prod_inter_mul_prod_sdiff s t id, ← prod_inter_mul_prod_sdiff t s id,
    inter_comm t s]
  exact Nat.mul_le_mul_left _ hdiff

/-- Nine repeated prime factors would force the product of the first eleven odd primes
times the product of the first nine to be bounded above by the integer. -/
theorem three_single_factors {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 11) :
    3 ≤ (n.primeFactors.filter fun p => n.factorization p = 1).card := by
  let t := n.primeFactors.filter fun p => n.factorization p ≠ 1
  have fact (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ho.pos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have elig (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ p % 2 = 1 :=
    ⟨Nat.prime_of_mem_primeFactors hp,Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))⟩
  by_contra! hfew
  have htc : 9 ≤ t.card := by
    have hpart := card_filter_add_card_filter_not (s := n.primeFactors)
      (fun p => n.factorization p = 1)
    have hpart' : (n.primeFactors.filter fun p => n.factorization p = 1).card + t.card =
        n.primeFactors.card := by simpa [t, ne_eq] using hpart
    omega
  have h9 := primorial_floor (k := 29) (by decide) t
    (fun p hp => elig p (mem_filter.mp hp).1)
    (show (initialOddPrimes 29).card ≤ t.card from
      (by decide : (initialOddPrimes 29).card = 9) ▸ htc)
  have h11 := primorial_floor (k := 37) (by decide) n.primeFactors elig
    (by rw [hc]; decide)
  have hpows : n.primeFactors.prod id * t.prod id ≤ n := by
    apply le_trans _ (Nat.prod_primeFactors_pow_factorization ho.pos.ne').ge
    change _ * (n.primeFactors.filter fun p => n.factorization p ≠ 1).prod id ≤ _
    rw [prod_filter, ← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have hpos := (elig p hp).1.pos
    have he := fact p hp
    change p * (if n.factorization p ≠ 1 then p else 1) ≤ p ^ n.factorization p
    split_ifs with h
    · rw [← pow_two]
      exact Nat.pow_le_pow_right hpos (by omega)
    · simp_all
  have numeric : 10^21 ≤ (initialOddPrimes 37).prod id * (initialOddPrimes 29).prod id := by
    decide +kernel
  exact hn.not_ge (numeric.trans ((Nat.mul_le_mul h11 h9).trans hpows))

/-- Three distinct odd primes of exponent one supply three factors of two in the divisor sum. -/
theorem eight_dvd_sigma_of_eleven {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 11) : 8 ∣ sigma 1 n := by
  let s := n.primeFactors.filter fun p => n.factorization p = 1
  have h8 : 8 ∣ 2^s.card := Nat.pow_dvd_pow 2 (three_single_factors hn ho hc)
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne']
  apply h8.trans
  change 2 ^ (n.primeFactors.filter fun p => n.factorization p = 1).card ∣ _
  rw [← prod_const (s := n.primeFactors.filter fun p => n.factorization p = 1) 2, prod_filter]
  apply prod_dvd_prod_of_dvd
  intro p hp
  split_ifs with he
  · rw [he]
    have h := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    simp [Finset.sum_range_succ]
    omega
  · exact one_dvd _

theorem four_dvd_sigma_of_eleven {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 11) : 4 ∣ sigma 1 n :=
  (by decide : 4 ∣ 8).trans (eight_dvd_sigma_of_eleven hn ho hc)

/-- For an abundant odd integer in this range the excess of the proper divisor sum is 2 mod 4. -/
theorem excess_mod_four_of_eleven {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 11) (ha : n.Abundant) :
    (n.properDivisors.sum id - n) % 4 = 2 := by
  obtain ⟨s, hs⟩ := four_dvd_sigma_of_eleven hn ho hc
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  change n.properDivisors.sum id + n = 4 * s at hs
  change n < n.properDivisors.sum id at ha
  have hodd := Nat.odd_iff.mp ho
  omega

end OMA.WeirdEleven
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3 OMA.WeirdTwelve
open OMA.WeirdTen
open OMA.WeirdEleven
namespace OMA.WeirdTen.CombinedEleven

theorem geom_three (e : ℕ) : geom 3 e = (3^(e+1)-1)/2 := by
  have h : 2 * geom 3 e + 1 = 3^(e+1) := by
    induction e with
    | zero => simp [geom]
    | succ e ih =>
      rw [geom, Finset.sum_range_succ]
      change 2 * (geom 3 e + 3^(e+1)) + 1 = _
      rw [pow_succ (n:=e+1)]
      omega
  omega

private theorem exponent_le {n e : ℕ} {tail : List (ℕ×ℕ)}
    (f : Actual n ((3,e)::tail)) (cap : n<10^21)
    (len : tail.length=10) (lb : ∀ a∈tail, 4 ≤ a.1) : e≤18 := by
  have ht := Actual.minRest_le (pre:=[(3,e)]) (tail:=tail) f primeAtlasFull (by decide) lb
  rw [len] at ht
  have floor : 1236789689135 ≤ factValue tail := by
    exact (show (minRest12 1300 10 primeAtlas).1 = 1236789689135 by decide) ▸ ht
  have hv : 3^e * factValue tail = n := f.value
  by_contra! many
  have p : 3^19 ≤ 3^e := Nat.pow_le_pow_right (by decide) many
  have bound := Nat.mul_le_mul p floor
  rw [hv] at bound
  omega

theorem from_short_rows
    (rows : ∀ e : ℕ, 0 < e → e ≤ 18 → root 20000 e Replay.wide = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H2 := by
  intro n cap ho ab prim div card
  let E := n.properDivisors.sum id-n
  by_cases high : 80 ≤ E
  · exact High.eleven_high80 cap ho ab prim div card high
  obtain ⟨e,tail,_,len,f⟩ := elevenFactorization ho ab prim div card
  have he : 0<e := (f.factors (3,e) (by simp)).2.2
  have floor : ∀ a∈tail, 4≤a.1 := fun a ha => (List.pairwise_cons.mp f.sorted).1 a ha
  have modfour : E%4=2 := excess_mod_four_of_eleven cap ho card ab
  have pos : n<n.properDivisors.sum id := ab
  have eqn : sigma 1 n = 2*n+E := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change n.properDivisors.sum id+n = 2*n+(n.properDivisors.sum id-n)
    omega
  have bits : Replay.Low.Valid (3^e) (Narrow.extend 3 e Replay.Low.initial) := by
    simpa using Narrow.valid_extend (e:=e) (by decide : 0<1) Nat.prime_three
      (by decide) Replay.Low.valid_initial
  have row := rows e he (exponent_le f cap len floor)
  rw [root, ← geom_three] at row
  exact Combo.run_sound Window.pairTests_sound cap (by omega) modfour (by dsimp [E]; omega) eqn 10
    (pre:=[(3,e)]) (tail:=tail) len f (low:=Narrow.extend 3 e Replay.Low.initial)
    (by simpa [factValue] using bits) Replay.wideAtlas (by decide) floor
    (by simpa [factValue,factSigma] using row)

end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
def u0 := first 1
def u1 := first 2
def u2 := first 3
def u3 := first 4
def u4 := first 5
def u5 := first 6
def u6 := first 7
def u7 := first 8
def u8 := first 9
def u9 := first 10
def u10 := first 11
def u11 := first 12
def u12 := first 13
def u13 := first 14
def u14 := first 15
def u15 := first 16
def u16 := first 17
def u17 := first 18
def u18 := next u0 0
def u19 := next u0 1
def u20 := next u0 3
def u21 := next u0 48
def u22 := next u0 49
def u23 := next u0 50
def u24 := next u0 51
def u25 := next u0 96
def u26 := next u1 48
def u27 := next u1 49
def u28 := next u1 50
def u29 := next u2 48
def u30 := next u2 96
def u31 := next u2 97
def u32 := next u2 144
def u33 := next u3 48
def u34 := next u5 48
def u35 := next u18 144
def u36 := next u18 145
def u37 := next u18 146
def u38 := next u18 192
def u39 := next u18 193
def u40 := next u18 240
def u41 := next u19 48
def u42 := next u19 144
def u43 := next u21 96
def u44 := next u21 98
def u45 := next u21 145
def u46 := next u21 192
def u47 := next u22 96
def u48 := next u22 145
def u49 := next u23 96
def u50 := next u25 144
def u51 := next u26 96
def u52 := next u26 193
def u53 := next u26 240
def u54 := next u26 288
def u55 := next u28 240
def u56 := next u29 96
def u57 := next u29 193
def u58 := next u29 240
def u59 := next u29 288
def u60 := next u30 144
def u61 := next u33 240
def u62 := next u35 240
def u63 := next u35 241
def u64 := next u35 288
def u65 := next u35 289
def u66 := next u35 384
def u67 := next u36 240
def u68 := next u36 288
def u69 := next u37 240
def u70 := next u38 240
def u71 := next u38 241
def u72 := next u38 288
def u73 := next u39 240
def u74 := next u43 145
def u75 := next u43 192
def u76 := next u43 193
def u77 := next u43 240
def u78 := next u43 241
def u79 := next u44 192
def u80 := next u45 192
def u81 := next u47 145
def u82 := next u47 192
def u83 := next u49 192
def u84 := next u49 240
def u85 := next u53 288
def u86 := next u58 288
def u87 := next u60 240
def u88 := next u62 288
def u89 := next u62 289
def u90 := next u62 384
def u91 := next u62 385
def u92 := next u62 480
def u93 := next u62 528
def u94 := next u63 288
def u95 := next u63 384
def u96 := next u64 384
def u97 := next u64 432
def u98 := next u64 480
def u99 := next u67 288
def u100 := next u67 384
def u101 := next u68 384
def u102 := next u70 288
def u103 := next u70 289
def u104 := next u70 384
def u105 := next u73 288
def u106 := next u74 192
def u107 := next u74 240
def u108 := next u74 288
def u109 := next u74 336
def u110 := next u75 240
def u111 := next u75 241
def u112 := next u75 288
def u113 := next u75 336
def u114 := next u76 240
def u115 := next u77 288
def u116 := next u80 240
def u117 := next u81 336
def u118 := next u82 288
def u119 := next u83 240
def u120 := next u83 288
def u121 := next u85 336
def u122 := next u86 384
def u123 := next u87 288
def u124 := next u88 384
def u125 := next u88 385
def u126 := next u88 433
def u127 := next u88 480
def u128 := next u88 481
def u129 := next u88 528
def u130 := next u88 576
def u131 := next u88 624
def u132 := next u88 672
def u133 := next u88 720
def u134 := next u88 768
def u135 := next u88 816
def u136 := next u89 384
def u137 := next u89 480
def u138 := next u90 480
def u139 := next u90 528
def u140 := next u90 576
def u141 := next u90 624
def u142 := next u92 528
def u143 := next u94 384
def u144 := next u94 480
def u145 := next u94 528
def u146 := next u96 432
def u147 := next u96 480
def u148 := next u96 528
def u149 := next u97 480
def u150 := next u99 384
def u151 := next u99 480
def u152 := next u99 528
def u153 := next u102 384
def u154 := next u102 480
def u155 := next u102 528
def u156 := next u102 576
def u157 := next u106 336
def u158 := next u106 384
def u159 := next u107 288
def u160 := next u107 336
def u161 := next u110 288
def u162 := next u110 336
def u163 := next u110 384
def u164 := next u112 336
def u165 := next u112 384
def u166 := next u115 336
def u167 := next u121 384
def u168 := next u124 624
def u169 := next u124 672
def u170 := next u124 768
def u171 := next u124 816
def u172 := next u124 864
def u173 := next u124 912
def u174 := next u124 960
def u175 := next u124 1008
def u176 := next u124 1056
def u177 := next u124 1104
def u178 := next u127 528
def u179 := next u127 576
def u180 := next u127 624
def u181 := next u127 672
def u182 := next u127 720
def u183 := next u127 768
def u184 := next u127 816
def u185 := next u127 864
def u186 := next u127 912
def u187 := next u129 576
def u188 := next u129 624
def u189 := next u129 672
def u190 := next u129 720
def u191 := next u129 768
def u192 := next u129 816
def u193 := next u129 864
def u194 := next u130 624
def u195 := next u130 672
def u196 := next u130 720
def u197 := next u130 768
def u198 := next u130 816
def u199 := next u131 672
def u200 := next u131 720
def u201 := next u132 720
def u202 := next u138 528
def u203 := next u138 576
def u204 := next u138 624
def u205 := next u139 576
def u206 := next u146 480
def u207 := next u153 480
def u208 := next u153 528
def u209 := next u153 576
def u210 := next u153 624
def u211 := next u154 528
def u212 := next u155 576
def u213 := next u161 576
def u214 := next u161 624
def u215 := next u161 672
def u216 := next u161 720
def u217 := next u162 384
def u218 := next u162 576
def u219 := next u164 384
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h99 : remainder u99 [384,528,480] = true := by decide +kernel
theorem h0 : remainder u0 [0,48,49,50,1,96,51,3] = true := by decide +kernel
theorem h127 : remainder u127 [528,720,624,576,672,768,816,864,912] = true := by decide +kernel
theorem h82 : remainder u82 [288] = true := by decide +kernel
theorem h121 : remainder u121 [384] = true := by decide +kernel
theorem h44 : remainder u44 [192] = true := by decide +kernel
theorem v119 : Good u119 := by decide +kernel
theorem h70 : remainder u70 [288,384,289] = true := by decide +kernel
theorem h75 : remainder u75 [240,288,241,336] = true := by decide +kernel
theorem v206 : Good u206 := by decide +kernel
theorem v32 : Good u32 := by decide +kernel
theorem v144 : Good u144 := by decide +kernel
theorem v186 : Good u186 := by decide +kernel
theorem v135 : Good u135 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h131 : remainder u131 [672,720] = true := by decide +kernel
theorem h153 : remainder u153 [480,576,528,624] = true := by decide +kernel
theorem v187 : Good u187 := by decide +kernel
theorem h87 : remainder u87 [288] = true := by decide +kernel
theorem v217 : Good u217 := by decide +kernel
theorem h63 : remainder u63 [288,384] = true := by decide +kernel
theorem h112 : remainder u112 [336,384] = true := by decide +kernel
theorem v59 : Good u59 := by decide +kernel
theorem h83 : remainder u83 [240,288] = true := by decide +kernel
theorem v191 : Good u191 := by decide +kernel
theorem v192 : Good u192 := by decide +kernel
theorem v158 : Good u158 := by decide +kernel
theorem v201 : Good u201 := by decide +kernel
theorem v14 : Good u14 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v108 : Good u108 := by decide +kernel
theorem h107 : remainder u107 [288,336] = true := by decide +kernel
theorem v104 : Good u104 := by decide +kernel
theorem h129 : remainder u129 [576,624,720,672,768,816,864] = true := by decide +kernel
theorem v48 : Good u48 := by decide +kernel
theorem v180 : Good u180 := by decide +kernel
theorem h38 : remainder u38 [240,241,288] = true := by decide +kernel
theorem h155 : remainder u155 [576] = true := by decide +kernel
theorem v4 : Good u4 := by decide +kernel
theorem v199 : Good u199 := by decide +kernel
theorem v218 : Good u218 := by decide +kernel
theorem v176 : Good u176 := by decide +kernel
theorem v126 : Good u126 := by decide +kernel
theorem v7 : Good u7 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h1 : remainder u1 [48,50,49] = true := by decide +kernel
theorem h92 : remainder u92 [528] = true := by decide +kernel
theorem h85 : remainder u85 [336] = true := by decide +kernel
theorem h81 : remainder u81 [336] = true := by decide +kernel
theorem h86 : remainder u86 [384] = true := by decide +kernel
theorem v111 : Good u111 := by decide +kernel
theorem v189 : Good u189 := by decide +kernel
theorem v149 : Good u149 := by decide +kernel
theorem v113 : Good u113 := by decide +kernel
theorem h30 : remainder u30 [144] = true := by decide +kernel
theorem v150 : Good u150 := by decide +kernel
theorem v185 : Good u185 := by decide +kernel
theorem v128 : Good u128 := by decide +kernel
theorem v8 : Good u8 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h89 : remainder u89 [384,480] = true := by decide +kernel
theorem h90 : remainder u90 [480,528,576,624] = true := by decide +kernel
theorem v100 : Good u100 := by decide +kernel
theorem h18 : remainder u18 [144,192,145,193,146,240] = true := by decide +kernel
theorem v173 : Good u173 := by decide +kernel
theorem v190 : Good u190 := by decide +kernel
theorem v181 : Good u181 := by decide +kernel
theorem v116 : Good u116 := by decide +kernel
theorem h97 : remainder u97 [480] = true := by decide +kernel
theorem v205 : Good u205 := by decide +kernel
theorem v109 : Good u109 := by decide +kernel
theorem v20 : Good u20 := by decide +kernel
theorem v125 : Good u125 := by decide +kernel
theorem v12 : Good u12 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v71 : Good u71 := by decide +kernel
theorem h23 : remainder u23 [96] = true := by decide +kernel
theorem v42 : Good u42 := by decide +kernel
theorem h110 : remainder u110 [288,336,384] = true := by decide +kernel
theorem v41 : Good u41 := by decide +kernel
theorem v212 : Good u212 := by decide +kernel
theorem v31 : Good u31 := by decide +kernel
theorem v55 : Good u55 := by decide +kernel
theorem v84 : Good u84 := by decide +kernel
theorem v34 : Good u34 := by decide +kernel
theorem h25 : remainder u25 [144] = true := by decide +kernel
theorem v57 : Good u57 := by decide +kernel
theorem v151 : Good u151 := by decide +kernel
theorem v17 : Good u17 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h146 : remainder u146 [480] = true := by decide +kernel
theorem h94 : remainder u94 [480,384,528] = true := by decide +kernel
theorem v27 : Good u27 := by decide +kernel
theorem v142 : Good u142 := by decide +kernel
theorem h26 : remainder u26 [240,96,193,288] = true := by decide +kernel
theorem v171 : Good u171 := by decide +kernel
theorem v172 : Good u172 := by decide +kernel
theorem v95 : Good u95 := by decide +kernel
theorem h22 : remainder u22 [96,145] = true := by decide +kernel
theorem v184 : Good u184 := by decide +kernel
theorem v98 : Good u98 := by decide +kernel
theorem v204 : Good u204 := by decide +kernel
theorem v136 : Good u136 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v72 : Good u72 := by decide +kernel
theorem h102 : remainder u102 [384,480,528,576] = true := by decide +kernel
theorem v163 : Good u163 := by decide +kernel
theorem v178 : Good u178 := by decide +kernel
theorem v170 : Good u170 := by decide +kernel
theorem v79 : Good u79 := by decide +kernel
theorem v52 : Good u52 := by decide +kernel
theorem h60 : remainder u60 [240] = true := by decide +kernel
theorem h115 : remainder u115 [336] = true := by decide +kernel
theorem v156 : Good u156 := by decide +kernel
theorem v175 : Good u175 := by decide +kernel
theorem v210 : Good u210 := by decide +kernel
theorem v137 : Good u137 := by decide +kernel
theorem v15 : Good u15 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h139 : remainder u139 [576] = true := by decide +kernel
theorem h47 : remainder u47 [192,145] = true := by decide +kernel
theorem h76 : remainder u76 [240] = true := by decide +kernel
theorem v188 : Good u188 := by decide +kernel
theorem h80 : remainder u80 [240] = true := by decide +kernel
theorem h45 : remainder u45 [192] = true := by decide +kernel
theorem v169 : Good u169 := by decide +kernel
theorem h37 : remainder u37 [240] = true := by decide +kernel
theorem v202 : Good u202 := by decide +kernel
theorem v40 : Good u40 := by decide +kernel
theorem v197 : Good u197 := by decide +kernel
theorem v216 : Good u216 := by decide +kernel
theorem v123 : Good u123 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v118 : Good u118 := by decide +kernel
theorem h154 : remainder u154 [528] = true := by decide +kernel
theorem h130 : remainder u130 [672,624,720,768,816] = true := by decide +kernel
theorem h138 : remainder u138 [528,576,624] = true := by decide +kernel
theorem v93 : Good u93 := by decide +kernel
theorem h35 : remainder u35 [240,288,241,289,384] = true := by decide +kernel
theorem v207 : Good u207 := by decide +kernel
theorem v101 : Good u101 := by decide +kernel
theorem v6 : Good u6 := by decide +kernel
theorem v213 : Good u213 := by decide +kernel
theorem v157 : Good u157 := by decide +kernel
theorem v143 : Good u143 := by decide +kernel
theorem h77 : remainder u77 [288] = true := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h106 : remainder u106 [336,384] = true := by decide +kernel
theorem h33 : remainder u33 [240] = true := by decide +kernel
theorem h67 : remainder u67 [288,384] = true := by decide +kernel
theorem h132 : remainder u132 [720] = true := by decide +kernel
theorem v114 : Good u114 := by decide +kernel
theorem h74 : remainder u74 [192,240,288,336] = true := by decide +kernel
theorem h96 : remainder u96 [432,480,528] = true := by decide +kernel
theorem h68 : remainder u68 [384] = true := by decide +kernel
theorem v214 : Good u214 := by decide +kernel
theorem v215 : Good u215 := by decide +kernel
theorem v141 : Good u141 := by decide +kernel
theorem v160 : Good u160 := by decide +kernel
theorem v198 : Good u198 := by decide +kernel
theorem v13 : Good u13 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h124 : remainder u124 [912,768,816,672,864,624,960,1008,1056,1104] = true := by decide +kernel
theorem v24 : Good u24 := by decide +kernel
theorem v147 : Good u147 := by decide +kernel
theorem v65 : Good u65 := by decide +kernel
theorem v133 : Good u133 := by decide +kernel
theorem v179 : Good u179 := by decide +kernel
theorem v69 : Good u69 := by decide +kernel
theorem v168 : Good u168 := by decide +kernel
theorem v183 : Good u183 := by decide +kernel
theorem v134 : Good u134 := by decide +kernel
theorem v159 : Good u159 := by decide +kernel
theorem h19 : remainder u19 [144,48] = true := by decide +kernel
theorem v117 : Good u117 := by decide +kernel
theorem v9 : Good u9 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v51 : Good u51 := by decide +kernel
theorem v61 : Good u61 := by decide +kernel
theorem h161 : remainder u161 [624,672,576,720] = true := by decide +kernel
theorem v166 : Good u166 := by decide +kernel
theorem v182 : Good u182 := by decide +kernel
theorem v50 : Good u50 := by decide +kernel
theorem v165 : Good u165 := by decide +kernel
theorem v120 : Good u120 := by decide +kernel
theorem v54 : Good u54 := by decide +kernel
theorem v148 : Good u148 := by decide +kernel
theorem v122 : Good u122 := by decide +kernel
theorem v78 : Good u78 := by decide +kernel
theorem v177 : Good u177 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h62 : remainder u62 [288,384,480,289,528,385] = true := by decide +kernel
theorem h36 : remainder u36 [240,288] = true := by decide +kernel
theorem h88 : remainder u88 [384,480,528,576,624,672,720,768,385,481,433,816] = true := by decide +kernel
theorem v140 : Good u140 := by decide +kernel
theorem h21 : remainder u21 [96,145,98,192] = true := by decide +kernel
theorem v105 : Good u105 := by decide +kernel
theorem v194 : Good u194 := by decide +kernel
theorem v196 : Good u196 := by decide +kernel
theorem v91 : Good u91 := by decide +kernel
theorem v219 : Good u219 := by decide +kernel
theorem v200 : Good u200 := by decide +kernel
theorem v152 : Good u152 := by decide +kernel
theorem v193 : Good u193 := by decide +kernel
theorem v16 : Good u16 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h2 : remainder u2 [48,96,97,144] = true := by decide +kernel
theorem h164 : remainder u164 [384] = true := by decide +kernel
theorem h49 : remainder u49 [192,240] = true := by decide +kernel
theorem h5 : remainder u5 [48] = true := by decide +kernel
theorem h3 : remainder u3 [48] = true := by decide +kernel
theorem v195 : Good u195 := by decide +kernel
theorem h53 : remainder u53 [288] = true := by decide +kernel
theorem v103 : Good u103 := by decide +kernel
theorem h28 : remainder u28 [240] = true := by decide +kernel
theorem v203 : Good u203 := by decide +kernel
theorem v167 : Good u167 := by decide +kernel
theorem v211 : Good u211 := by decide +kernel
theorem v145 : Good u145 := by decide +kernel
theorem v10 : Good u10 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem h162 : remainder u162 [384,576] = true := by decide +kernel
theorem h58 : remainder u58 [288] = true := by decide +kernel
theorem h43 : remainder u43 [192,145,240,193,241] = true := by decide +kernel
theorem h29 : remainder u29 [240,288,193,96] = true := by decide +kernel
theorem h64 : remainder u64 [384,432,480] = true := by decide +kernel
theorem h39 : remainder u39 [240] = true := by decide +kernel
theorem v209 : Good u209 := by decide +kernel
theorem v208 : Good u208 := by decide +kernel
theorem v174 : Good u174 := by decide +kernel
theorem v66 : Good u66 := by decide +kernel
theorem h73 : remainder u73 [288] = true := by decide +kernel
theorem v46 : Good u46 := by decide +kernel
theorem v56 : Good u56 := by decide +kernel
theorem v11 : Good u11 := by decide +kernel
end OMA.WeirdTen.CombinedEleven
end

section
namespace OMA.WeirdTen.CombinedEleven
theorem v124 : Good u124 := joinKeys u124 [912,768,816,672,864,624,960,1008,1056,1104] h124 [⟨912,v173⟩,⟨768,v170⟩,⟨816,v171⟩,⟨672,v169⟩,⟨864,v172⟩,⟨624,v168⟩,⟨960,v174⟩,⟨1008,v175⟩,⟨1056,v176⟩,⟨1104,v177⟩] rfl
theorem v127 : Good u127 := joinKeys u127 [528,720,624,576,672,768,816,864,912] h127 [⟨528,v178⟩,⟨720,v182⟩,⟨624,v180⟩,⟨576,v179⟩,⟨672,v181⟩,⟨768,v183⟩,⟨816,v184⟩,⟨864,v185⟩,⟨912,v186⟩] rfl
theorem v129 : Good u129 := joinKeys u129 [576,624,720,672,768,816,864] h129 [⟨576,v187⟩,⟨624,v188⟩,⟨720,v190⟩,⟨672,v189⟩,⟨768,v191⟩,⟨816,v192⟩,⟨864,v193⟩] rfl
theorem v130 : Good u130 := joinKeys u130 [672,624,720,768,816] h130 [⟨672,v195⟩,⟨624,v194⟩,⟨720,v196⟩,⟨768,v197⟩,⟨816,v198⟩] rfl
theorem v131 : Good u131 := joinKeys u131 [672,720] h131 [⟨672,v199⟩,⟨720,v200⟩] rfl
theorem v132 : Good u132 := joinKeys u132 [720] h132 [⟨720,v201⟩] rfl
theorem v138 : Good u138 := joinKeys u138 [528,576,624] h138 [⟨528,v202⟩,⟨576,v203⟩,⟨624,v204⟩] rfl
theorem v139 : Good u139 := joinKeys u139 [576] h139 [⟨576,v205⟩] rfl
theorem v146 : Good u146 := joinKeys u146 [480] h146 [⟨480,v206⟩] rfl
theorem v153 : Good u153 := joinKeys u153 [480,576,528,624] h153 [⟨480,v207⟩,⟨576,v209⟩,⟨528,v208⟩,⟨624,v210⟩] rfl
theorem v154 : Good u154 := joinKeys u154 [528] h154 [⟨528,v211⟩] rfl
theorem v155 : Good u155 := joinKeys u155 [576] h155 [⟨576,v212⟩] rfl
theorem v161 : Good u161 := joinKeys u161 [624,672,576,720] h161 [⟨624,v214⟩,⟨672,v215⟩,⟨576,v213⟩,⟨720,v216⟩] rfl
theorem v162 : Good u162 := joinKeys u162 [384,576] h162 [⟨384,v217⟩,⟨576,v218⟩] rfl
theorem v164 : Good u164 := joinKeys u164 [384] h164 [⟨384,v219⟩] rfl
theorem v88 : Good u88 := joinKeys u88 [384,480,528,576,624,672,720,768,385,481,433,816] h88 [⟨384,v124⟩,⟨480,v127⟩,⟨528,v129⟩,⟨576,v130⟩,⟨624,v131⟩,⟨672,v132⟩,⟨720,v133⟩,⟨768,v134⟩,⟨385,v125⟩,⟨481,v128⟩,⟨433,v126⟩,⟨816,v135⟩] rfl
theorem v89 : Good u89 := joinKeys u89 [384,480] h89 [⟨384,v136⟩,⟨480,v137⟩] rfl
theorem v90 : Good u90 := joinKeys u90 [480,528,576,624] h90 [⟨480,v138⟩,⟨528,v139⟩,⟨576,v140⟩,⟨624,v141⟩] rfl
theorem v92 : Good u92 := joinKeys u92 [528] h92 [⟨528,v142⟩] rfl
theorem v94 : Good u94 := joinKeys u94 [480,384,528] h94 [⟨480,v144⟩,⟨384,v143⟩,⟨528,v145⟩] rfl
theorem v96 : Good u96 := joinKeys u96 [432,480,528] h96 [⟨432,v146⟩,⟨480,v147⟩,⟨528,v148⟩] rfl
theorem v97 : Good u97 := joinKeys u97 [480] h97 [⟨480,v149⟩] rfl
theorem v99 : Good u99 := joinKeys u99 [384,528,480] h99 [⟨384,v150⟩,⟨528,v152⟩,⟨480,v151⟩] rfl
theorem v102 : Good u102 := joinKeys u102 [384,480,528,576] h102 [⟨384,v153⟩,⟨480,v154⟩,⟨528,v155⟩,⟨576,v156⟩] rfl
theorem v106 : Good u106 := joinKeys u106 [336,384] h106 [⟨336,v157⟩,⟨384,v158⟩] rfl
theorem v107 : Good u107 := joinKeys u107 [288,336] h107 [⟨288,v159⟩,⟨336,v160⟩] rfl
theorem v110 : Good u110 := joinKeys u110 [288,336,384] h110 [⟨288,v161⟩,⟨336,v162⟩,⟨384,v163⟩] rfl
theorem v112 : Good u112 := joinKeys u112 [336,384] h112 [⟨336,v164⟩,⟨384,v165⟩] rfl
theorem v115 : Good u115 := joinKeys u115 [336] h115 [⟨336,v166⟩] rfl
theorem v121 : Good u121 := joinKeys u121 [384] h121 [⟨384,v167⟩] rfl
theorem v62 : Good u62 := joinKeys u62 [288,384,480,289,528,385] h62 [⟨288,v88⟩,⟨384,v90⟩,⟨480,v92⟩,⟨289,v89⟩,⟨528,v93⟩,⟨385,v91⟩] rfl
theorem v63 : Good u63 := joinKeys u63 [288,384] h63 [⟨288,v94⟩,⟨384,v95⟩] rfl
theorem v64 : Good u64 := joinKeys u64 [384,432,480] h64 [⟨384,v96⟩,⟨432,v97⟩,⟨480,v98⟩] rfl
theorem v67 : Good u67 := joinKeys u67 [288,384] h67 [⟨288,v99⟩,⟨384,v100⟩] rfl
theorem v68 : Good u68 := joinKeys u68 [384] h68 [⟨384,v101⟩] rfl
theorem v70 : Good u70 := joinKeys u70 [288,384,289] h70 [⟨288,v102⟩,⟨384,v104⟩,⟨289,v103⟩] rfl
theorem v73 : Good u73 := joinKeys u73 [288] h73 [⟨288,v105⟩] rfl
theorem v74 : Good u74 := joinKeys u74 [192,240,288,336] h74 [⟨192,v106⟩,⟨240,v107⟩,⟨288,v108⟩,⟨336,v109⟩] rfl
theorem v75 : Good u75 := joinKeys u75 [240,288,241,336] h75 [⟨240,v110⟩,⟨288,v112⟩,⟨241,v111⟩,⟨336,v113⟩] rfl
theorem v76 : Good u76 := joinKeys u76 [240] h76 [⟨240,v114⟩] rfl
theorem v77 : Good u77 := joinKeys u77 [288] h77 [⟨288,v115⟩] rfl
theorem v80 : Good u80 := joinKeys u80 [240] h80 [⟨240,v116⟩] rfl
theorem v81 : Good u81 := joinKeys u81 [336] h81 [⟨336,v117⟩] rfl
theorem v82 : Good u82 := joinKeys u82 [288] h82 [⟨288,v118⟩] rfl
theorem v83 : Good u83 := joinKeys u83 [240,288] h83 [⟨240,v119⟩,⟨288,v120⟩] rfl
theorem v85 : Good u85 := joinKeys u85 [336] h85 [⟨336,v121⟩] rfl
theorem v86 : Good u86 := joinKeys u86 [384] h86 [⟨384,v122⟩] rfl
theorem v87 : Good u87 := joinKeys u87 [288] h87 [⟨288,v123⟩] rfl
theorem v35 : Good u35 := joinKeys u35 [240,288,241,289,384] h35 [⟨240,v62⟩,⟨288,v64⟩,⟨241,v63⟩,⟨289,v65⟩,⟨384,v66⟩] rfl
theorem v36 : Good u36 := joinKeys u36 [240,288] h36 [⟨240,v67⟩,⟨288,v68⟩] rfl
theorem v37 : Good u37 := joinKeys u37 [240] h37 [⟨240,v69⟩] rfl
theorem v38 : Good u38 := joinKeys u38 [240,241,288] h38 [⟨240,v70⟩,⟨241,v71⟩,⟨288,v72⟩] rfl
theorem v39 : Good u39 := joinKeys u39 [240] h39 [⟨240,v73⟩] rfl
theorem v43 : Good u43 := joinKeys u43 [192,145,240,193,241] h43 [⟨192,v75⟩,⟨145,v74⟩,⟨240,v77⟩,⟨193,v76⟩,⟨241,v78⟩] rfl
theorem v44 : Good u44 := joinKeys u44 [192] h44 [⟨192,v79⟩] rfl
theorem v45 : Good u45 := joinKeys u45 [192] h45 [⟨192,v80⟩] rfl
theorem v47 : Good u47 := joinKeys u47 [192,145] h47 [⟨192,v82⟩,⟨145,v81⟩] rfl
theorem v49 : Good u49 := joinKeys u49 [192,240] h49 [⟨192,v83⟩,⟨240,v84⟩] rfl
theorem v53 : Good u53 := joinKeys u53 [288] h53 [⟨288,v85⟩] rfl
theorem v58 : Good u58 := joinKeys u58 [288] h58 [⟨288,v86⟩] rfl
theorem v60 : Good u60 := joinKeys u60 [240] h60 [⟨240,v87⟩] rfl
theorem v18 : Good u18 := joinKeys u18 [144,192,145,193,146,240] h18 [⟨144,v35⟩,⟨192,v38⟩,⟨145,v36⟩,⟨193,v39⟩,⟨146,v37⟩,⟨240,v40⟩] rfl
theorem v19 : Good u19 := joinKeys u19 [144,48] h19 [⟨144,v42⟩,⟨48,v41⟩] rfl
theorem v21 : Good u21 := joinKeys u21 [96,145,98,192] h21 [⟨96,v43⟩,⟨145,v45⟩,⟨98,v44⟩,⟨192,v46⟩] rfl
theorem v22 : Good u22 := joinKeys u22 [96,145] h22 [⟨96,v47⟩,⟨145,v48⟩] rfl
theorem v23 : Good u23 := joinKeys u23 [96] h23 [⟨96,v49⟩] rfl
theorem v25 : Good u25 := joinKeys u25 [144] h25 [⟨144,v50⟩] rfl
theorem v26 : Good u26 := joinKeys u26 [240,96,193,288] h26 [⟨240,v53⟩,⟨96,v51⟩,⟨193,v52⟩,⟨288,v54⟩] rfl
theorem v28 : Good u28 := joinKeys u28 [240] h28 [⟨240,v55⟩] rfl
theorem v29 : Good u29 := joinKeys u29 [240,288,193,96] h29 [⟨240,v58⟩,⟨288,v59⟩,⟨193,v57⟩,⟨96,v56⟩] rfl
theorem v30 : Good u30 := joinKeys u30 [144] h30 [⟨144,v60⟩] rfl
theorem v33 : Good u33 := joinKeys u33 [240] h33 [⟨240,v61⟩] rfl
theorem v0 : Good u0 := joinKeys u0 [0,48,49,50,1,96,51,3] h0 [⟨0,v18⟩,⟨48,v21⟩,⟨49,v22⟩,⟨50,v23⟩,⟨1,v19⟩,⟨96,v25⟩,⟨51,v24⟩,⟨3,v20⟩] rfl
theorem v1 : Good u1 := joinKeys u1 [48,50,49] h1 [⟨48,v26⟩,⟨50,v28⟩,⟨49,v27⟩] rfl
theorem v2 : Good u2 := joinKeys u2 [48,96,97,144] h2 [⟨48,v29⟩,⟨96,v30⟩,⟨97,v31⟩,⟨144,v32⟩] rfl
theorem v3 : Good u3 := joinKeys u3 [48] h3 [⟨48,v33⟩] rfl
theorem v5 : Good u5 := joinKeys u5 [48] h5 [⟨48,v34⟩] rfl
theorem row1 : root 20000 1 OMA.WeirdEleven.Replay.wide = true := result 1 v0
theorem row2 : root 20000 2 OMA.WeirdEleven.Replay.wide = true := result 2 v1
theorem row3 : root 20000 3 OMA.WeirdEleven.Replay.wide = true := result 3 v2
theorem row4 : root 20000 4 OMA.WeirdEleven.Replay.wide = true := result 4 v3
theorem row5 : root 20000 5 OMA.WeirdEleven.Replay.wide = true := result 5 v4
theorem row6 : root 20000 6 OMA.WeirdEleven.Replay.wide = true := result 6 v5
theorem row7 : root 20000 7 OMA.WeirdEleven.Replay.wide = true := result 7 v6
theorem row8 : root 20000 8 OMA.WeirdEleven.Replay.wide = true := result 8 v7
theorem row9 : root 20000 9 OMA.WeirdEleven.Replay.wide = true := result 9 v8
theorem row10 : root 20000 10 OMA.WeirdEleven.Replay.wide = true := result 10 v9
theorem row11 : root 20000 11 OMA.WeirdEleven.Replay.wide = true := result 11 v10
theorem row12 : root 20000 12 OMA.WeirdEleven.Replay.wide = true := result 12 v11
theorem row13 : root 20000 13 OMA.WeirdEleven.Replay.wide = true := result 13 v12
theorem row14 : root 20000 14 OMA.WeirdEleven.Replay.wide = true := result 14 v13
theorem row15 : root 20000 15 OMA.WeirdEleven.Replay.wide = true := result 15 v14
theorem row16 : root 20000 16 OMA.WeirdEleven.Replay.wide = true := result 16 v15
theorem row17 : root 20000 17 OMA.WeirdEleven.Replay.wide = true := result 17 v16
theorem row18 : root 20000 18 OMA.WeirdEleven.Replay.wide = true := result 18 v17
theorem allRows (e : ℕ) (he : 0 < e) (upper : e ≤ 18) :
    root 20000 e OMA.WeirdEleven.Replay.wide = true := by
  interval_cases e
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
end OMA.WeirdTen.CombinedEleven
end

section
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H2 :=
  OMA.WeirdTen.CombinedEleven.from_short_rows OMA.WeirdTen.CombinedEleven.allRows
end
