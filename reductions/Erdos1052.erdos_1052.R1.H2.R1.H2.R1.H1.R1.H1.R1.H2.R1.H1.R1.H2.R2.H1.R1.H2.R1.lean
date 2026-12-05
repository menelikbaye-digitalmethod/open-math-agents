import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# A single variable dyadic path in the 19423 branch

If all but one path of odd simple primes split into boundedly many doubling blocks, the
binary valuation is bounded. The exceptional path may use any positive exponents.
Dyadic scaling of a rational produces an odd composite strict upper integer, excluding
a whole interval of normalized endpoints of prime paths. This supplies a one-sided
abundance gap for the exceptional path. The remaining ordinary blocks and the repeated
prime cutoff use the results of @yuka30240 in PR 46195. The root card bound is from
@adammcarter. The separation of repeated-prime links follows board note 246800.
-/
-- Credit: @dkkn96

namespace SupplierChains

/-- The first integer strictly above the k-th dyadic scaling of X/A. -/

private theorem upper_bounds {X A : ℕ} (hA : 0 < A) (k : ℕ) :
    X*2^k < A*(X*2^k/A+1) ∧ A*(X*2^k/A+1) ≤ X*2^k+A := by
  constructor
  · exact Nat.lt_mul_div_succ _ hA
  · have := Nat.mul_div_le (X*2^k) A
    nlinarith

private theorem upper_step {X A : ℕ} (hA : 0 < A) (i : ℕ) :
    (X*2^(i+1)/A+1) = 2*(X*2^i/A+1) ∨ (X*2^(i+1)/A+1)+1 = 2*(X*2^i/A+1) := by
  have h₀ := upper_bounds (X := X) hA i
  have h₁ := upper_bounds (X := X) hA (i+1)
  have hx : X*2^(i+1) = 2*(X*2^i) := by rw [pow_succ]; ring
  have lo : 2*(X*2^i/A+1) ≤ (X*2^(i+1)/A+1)+1 := by
    by_contra! h; nlinarith [Nat.mul_le_mul_left A (by omega : (X*2^(i+1)/A+1)+2 ≤ 2*(X*2^i/A+1))]
  have hi : (X*2^(i+1)/A+1) ≤ 2*(X*2^i/A+1) := by
    by_contra! h; nlinarith [Nat.mul_le_mul_left A (by omega : 2*(X*2^i/A+1)+1 ≤ (X*2^(i+1)/A+1))]
  omega

private theorem exists_odd_upper {X A : ℕ} (hA : 0 < A) (I : ℕ) :
    ∃ i ≥ I, Odd ((X*2^i/A+1)) := by
  by_contra! h
  have hd (j : ℕ) : (X*2^(I+j)/A+1) = 2^j*(X*2^I/A+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rcases upper_step (X := X) hA (I+j) with e|e
      · rw [← Nat.add_assoc, e, ih, pow_succ]; ring
      · have hi := h (I+j+1) (by omega)
        rw [Nat.not_odd_iff_even] at hi
        obtain ⟨t, ht⟩ := hi
        omega
  have high := (upper_bounds (X := X) hA (I+A)).2
  rw [hd A, pow_add] at high
  have low := (upper_bounds (X := X) hA I).1
  have := Nat.mul_le_mul_left (2^A) (by omega : X*2^I+1 ≤ A*(X*2^I/A+1))
  have := Nat.lt_two_pow_self (n := A)
  nlinarith

/-- Every positive rational has a dyadic scaling whose strict upper integer is odd
and composite. Its existence gives a forbidden finite prefix for a prime chain. -/
theorem forbidden_dyadic_index {X A : ℕ} (hX : 0 < X) (hA : 0 < A) :
    ∃ k, Odd ((X*2^k/A+1)) ∧ ¬((X*2^k/A+1)).Prime := by
  let v := (2*A).factorization 2
  obtain ⟨i, hi, hodd⟩ := exists_odd_upper (X := X) hA (max v (A+1))
  let p := (X*2^i/A+1)
  have hpow : A < 2^i := lt_trans (by omega : A < i) Nat.lt_two_pow_self
  have hp : 1 < p := by
    have h := Nat.le_of_lt (lt_of_lt_of_le hpow (Nat.le_mul_of_pos_left (2^i) hX))
    have hf : 1 ≤ X*2^i/A := (Nat.le_div_iff_mul_le hA).mpr (by simpa using h)
    change 1 < X*2^i/A+1
    omega
  let m := (2*A/2^v)*p
  have hm2 : Nat.Coprime 2 m :=
    (Nat.coprime_ordCompl Nat.prime_two (by positivity : 2*A ≠ 0)).mul_right hodd.coprime_two_right.symm
  have hmpos : 0 < m := Nat.mul_pos (Nat.ordCompl_pos 2 (by positivity : 2*A ≠ 0)) (by omega)
  let b := m.totient
  have hb : 0 < b := Nat.totient_pos.mpr hmpos
  have hper : 2^b ≡ 1 [MOD m] := Nat.ModEq.pow_totient hm2
  have key : 2^(i+b) ≡ 2^i [MOD A*(2*p)] := by
    have e : 2^v*m = A*(2*p) := by
      dsimp [m]
      rw [← Nat.mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
      ring
    have ie : v+(i-v) = i := by omega
    have h := (hper.mul_left (2^(i-v))).mul_left' (2^v)
    rw [e] at h
    simpa only [mul_one, ← Nat.mul_assoc, ← pow_add, ← Nat.add_assoc, ie] using h
  have hk := key.mul_left X
  have hfloor : X*2^(i+b)/A ≡ X*2^i/A [MOD 2*p] := by
    change (X*2^(i+b)/A)%(2*p) = (X*2^i/A)%(2*p)
    simpa only [Nat.mod_mul_right_div_self] using congrArg (· / A) hk
  have hdom : (X*2^(i+b)/A+1) ≡ p [MOD 2*p] := hfloor.add_right 1
  have hd : p ∣ (X*2^(i+b)/A+1) := (hdom.dvd_iff (Nat.dvd_mul_left p 2)).mpr (dvd_refl _)
  have odd' : Odd ((X*2^(i+b)/A+1)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    have hnp := (Nat.not_even_iff_odd.mpr hodd)
    rw [even_iff_two_dvd] at hnp
    exact (hdom.dvd_iff (Nat.dvd_mul_right 2 p)).not.mpr hnp
  have hlt : p < (X*2^(i+b)/A+1) := by
    have h₀ := Nat.mul_div_le (X*2^i) A
    have hm : 2 ≤ 2^b := Nat.one_lt_two_pow (by omega)
    have hl := Nat.mul_le_mul_left (X*2^i) hm
    have he := (Nat.le_div_iff_mul_le hA).mpr
      (show (2*(X*2^i/A))*A ≤ X*2^(i+b) by rw [pow_add]; nlinarith)
    dsimp [p] at *
    omega
  exact ⟨i+b, odd', fun hh => (Nat.dvd_prime hh).mp hd |>.elim (by omega) (by omega)⟩

end SupplierChains
namespace SupplierChains

private theorem segment {f : ℕ → ℕ} {m : ℕ} (h : ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime)) (i d : ℕ) (hd : i+d ≤ m) :
    f (i+d) ≤ 2^d*f i ∧ 2^d*f i+1 ≤ f (i+d)+2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have p := ih (by omega)
    have q := h.1 (i+d) (by omega)
    rw [← Nat.add_assoc, pow_succ]
    constructor <;> nlinarith

/-- At a chosen binary position, every normalized endpoint lies in the cell specified by
an even integer or a prime. Past the endpoint the cell label is an even multiple of it. -/
private theorem cell {f : ℕ → ℕ} {m : ℕ} (h : ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime)) (k : ℕ) :
    ∃ u : ℕ, (Even u ∨ u.Prime) ∧
      2^k * f m ≤ 2^m*u ∧ 2^m*u < 2^k*f m +2^m := by
  by_cases hk : k ≤ m
  · let d := m-k
    have he : k+d=m := by dsimp [d]; omega
    have s := segment h k d (by omega)
    rw [he] at s
    have pows : 2^k*2^d = (2:ℕ)^m := by rw [←pow_add, he]
    have ua := Nat.mul_le_mul_left (2^k) s.1
    have ub := Nat.mul_le_mul_left (2^k) s.2
    have pos : 0 < 2^k := by positivity
    refine ⟨f k, h.2 k hk, ?_, ?_⟩
    · simpa only [← Nat.mul_assoc, pows] using ua
    · rw [Nat.mul_add, Nat.mul_one, ←Nat.mul_assoc, pows, Nat.mul_add, pows] at ub
      omega
  · let d := k-m
    have he : m+d=k := by dsimp [d]; omega
    have hd : d ≠ 0 := by dsimp [d]; omega
    have e : Even (2^d*f m) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 hd) _)
    have hh : 2^k * f m = 2^m * (2^d*f m) := by rw [←he, pow_add, mul_assoc]
    refine ⟨_, Or.inl e, hh.le, ?_⟩
    rw [←hh]
    have : 0 < 2^m := by positivity
    omega

/-- Integer form of the one-sided gap. The normalized endpoints f(m)/2^m never lie
in the nonempty interval (X/A, U/2^k), uniformly over all expanded prime paths. -/
theorem normalized_gap {X A : ℕ} (hX : 0 < X) (hA : 0 < A) :
    ∃ k U : ℕ, X*2^k < A*U ∧ ∀ (f : ℕ → ℕ) (m : ℕ),
      ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime) → X*2^m < A*f m → U*2^m ≤ 2^k*f m := by
  obtain ⟨k, ho, hnp⟩ := forbidden_dyadic_index hX hA
  let U := (X*2^k/A+1)
  have hb := upper_bounds (X := X) hA k
  refine ⟨k, U, hb.1, ?_⟩
  intro f m hf hlow
  obtain ⟨u, hvalid, hhi, hlo⟩ := cell hf k
  have hu : U ≤ u := by
    by_contra! hu
    have h1 : A*(2^m*u) ≤ (A*(U-1))*2^m :=
      by nlinarith [Nat.mul_le_mul_left (A*2^m) (show u ≤ U-1 by omega)]
    have h2 : A*(U-1) ≤ X*2^k := by
      simpa only [U, Nat.add_sub_cancel] using Nat.mul_div_le (X*2^k) A
    have h3 := Nat.mul_le_mul_right (2^m) h2
    have h4 := Nat.mul_le_mul_left A hhi
    have h5 := Nat.mul_lt_mul_of_pos_right hlow (by positivity : 0<2^k)
    nlinarith
  have hne : u ≠ U := by
    rintro rfl
    exact hvalid.elim (Nat.not_even_iff_odd.mpr ho) hnp
  have hstrict : U*2^m +2^m ≤ 2^m*u := by
    nlinarith [Nat.mul_le_mul_left (2^m) (by omega : U+1 ≤ u)]
  omega

end SupplierChains
namespace SupplierChains

private theorem append_label {f : ℕ → ℕ} {m t : ℕ} (h : ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime))
    (he : Even t ∨ t.Prime) (h₁ : t ≤ 2*f m) (h₂ : 2*f m ≤ t+1) :
    ∃ g : ℕ → ℕ, ((∀ i < (m+1), g (i+1) ≤ 2*g i ∧ 2*g i ≤ g (i+1)+1) ∧ ∀ i ≤ (m+1), Even (g i) ∨ (g i).Prime) ∧ g 0 = f 0 ∧ g (m+1) = t := by
  let g i := if i ≤ m then f i else t
  refine ⟨g, ⟨?_, ?_⟩, by simp [g], by simp [g]⟩
  · intro i hi
    by_cases hm : i < m
    · simpa [g, show i+1 ≤ m by omega, hm.le] using h.1 i hm
    · have e : i=m := by omega
      subst i
      simpa [g] using And.intro h₁ h₂
  · intro i hi
    by_cases hm : i ≤ m
    · simpa [g, hm] using h.2 i hm
    · simpa [g, hm] using he

private theorem append_even {f : ℕ → ℕ} {m : ℕ} (h : ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime)) (j : ℕ) :
    ∃ g : ℕ → ℕ, ((∀ i < (m+j), g (i+1) ≤ 2*g i ∧ 2*g i ≤ g (i+1)+1) ∧ ∀ i ≤ (m+j), Even (g i) ∨ (g i).Prime) ∧ g 0 = f 0 ∧ g (m+j) = 2^j*f m := by
  induction j with
  | zero => exact ⟨f, by simpa using h, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨g,hg,h0,he⟩ := ih
    obtain ⟨g',hg',h0',he'⟩ := append_label hg (t := 2*g (m+j))
      (Or.inl (even_iff_two_dvd.mpr (dvd_mul_right ..))) (le_refl _) (by omega)
    refine ⟨g', hg', h0'.trans h0, ?_⟩
    rw [show m+(j+1)=m+j+1 by omega, he', he, pow_succ]; ring

/-- A true sparse chain with positive, variable exponents embeds into Expanded. -/
private theorem encode {p e : ℕ → ℕ} (t : ℕ) (hp : ∀ i ≤ t, (p i).Prime)
    (hs : ∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) :
    let m := ∑ i ∈ Finset.range t, e i
    ∃ f : ℕ → ℕ, ((∀ i < m, f (i+1) ≤ 2*f i ∧ 2*f i ≤ f (i+1)+1) ∧ ∀ i ≤ m, Even (f i) ∨ (f i).Prime) ∧ f 0 = p 0 ∧ f m = p t := by
  induction t with
  | zero => exact ⟨p, ⟨by simp, fun i hi => Or.inr (hp i hi)⟩, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨f,hf,hf0,hft⟩ := ih (fun i hi => hp i (by omega)) (fun i hi => hs i (by omega))
    let m := ∑ i ∈ Finset.range t, e i
    let j := e t - 1
    have ht := hs t (by omega)
    have hej : e t = j+1 := by dsimp [j]; omega
    obtain ⟨g,hg,hg0,hgm⟩ := append_even hf j
    have hnext : p (t+1)+1=2*g (m+j) := by
      change g (m+j)=2^j*f m at hgm
      rw [ht.2, hej, pow_succ, hgm, hft]; ring
    obtain ⟨g', hg', h0', he'⟩ := append_label hg (Or.inr (hp (t+1) (le_refl _)))
      (by omega : p (t+1) ≤ 2*g (m+j)) (by omega : 2*g (m+j) ≤ p (t+1)+1)
    have hend : (∑ i ∈ Finset.range (t+1), e i) = m+j+1 := by
      rw [Finset.sum_range_succ, hej]; dsimp [m]; omega
    dsimp only
    rw [hend]
    exact ⟨g', hg', h0'.trans (hg0.trans hf0), he'⟩

private theorem telescope {p e : ℕ → ℕ} (t : ℕ) (hp : ∀ i ≤ t, (p i).Prime)
    (hs : ∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) :
    (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)) = ((p 0:ℚ)+1)*2^(∑ i ∈ Finset.range t, e i)/(p t:ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun i h => hp i (by omega)) (fun i h => hs i (by omega))
    have he : (p (t+1):ℚ)+1 = 2^(e t)*(p t:ℚ) := by exact_mod_cast (hs t (by omega)).2
    have ht : (p t:ℚ) ≠ 0 := by exact_mod_cast (hp t (by omega)).ne_zero
    have hn : (p (t+1):ℚ) ≠ 0 := by exact_mod_cast (hp (t+1) (by omega)).ne_zero
    simp only [Finset.prod_range_succ] at hprev ⊢
    rw [hprev, he, Finset.sum_range_succ, pow_add]
    field_simp

/-- With a fixed first prime, one chain can use unrestricted powers of two as its
link coefficients and its abundance still has a gap below each positive rational. -/
theorem fixed_root_gap (u A B : ℕ) (hA : 0<A) (hB : 0<B) :
    ∃ b : ℚ, b < (A:ℚ)/B ∧ ∀ (p e : ℕ → ℕ) (t : ℕ),
      p 0 = u → (∀ i ≤ t, (p i).Prime) →
      (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) →
      (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)) < (A:ℚ)/B → (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)) ≤ b := by
  obtain ⟨k, U, hb, hh⟩ := normalized_gap (X := (u+1)*B) (A := A) (by positivity) hA
  have hU : 0 < U := Nat.pos_of_ne_zero (by intro he; rw [he, Nat.mul_zero] at hb; omega)
  have hUq : (0:ℚ)<U := by exact_mod_cast hU
  have hBq : (0:ℚ)<B := by exact_mod_cast hB
  refine ⟨((u:ℚ)+1)*2^k/U, ?_, ?_⟩
  · apply (div_lt_div_iff₀ hUq hBq).mpr
    have hh' : (((u:ℚ)+1)*B)*2^k < (A:ℚ)*U := by exact_mod_cast hb
    linarith
  · intro p e t h0 hp hs hsmall
    obtain ⟨f,hf,_,hfm⟩ := encode t hp hs
    let m := ∑ i ∈ Finset.range t, e i
    have ht : (0:ℚ)<p t := by exact_mod_cast (hp t (le_refl t)).pos
    rw [telescope t hp hs, h0] at hsmall ⊢
    have hsmall' := (div_lt_div_iff₀ ht hBq).mp hsmall
    have hraw : (u+1)*B*2^m < A*f m := by
      rw [show f m = p t from hfm]
      exact_mod_cast (show ((u:ℚ)+1)*B*2^m < A*(p t:ℚ) by dsimp [m]; linarith)
    have hc := hh f m hf hraw
    rw [show f m = p t from hfm] at hc
    apply (div_le_div_iff₀ ht hUq).mpr
    have hcq : (U:ℚ)*2^m ≤ 2^k*(p t:ℚ) := by exact_mod_cast hc
    change ((u:ℚ)+1)*2^m*U ≤ ((u:ℚ)+1)*2^k*(p t:ℚ)
    nlinarith [mul_le_mul_of_nonneg_left hcq (by positivity : (0:ℚ) ≤ u+1)]

end SupplierChains
namespace SupplierChains

private theorem root_bound {p e : ℕ → ℕ} (t : ℕ) (hp : ∀ i ≤ t, (p i).Prime)
    (hs : ∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) :
    (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)) ≤ ((p 0:ℚ)+1)/((p 0:ℚ)-1) := by
  obtain ⟨f,hf,h0,hm⟩ := encode t hp hs
  let m := ∑ i ∈ Finset.range t, e i
  have h := (segment hf 0 m (by omega)).2
  rw [Nat.zero_add, h0] at h
  change 2^m*p 0+1 ≤ f m+2^m at h
  rw [show f m = p t from hm] at h
  have hq : (2:ℚ)^m*(p 0:ℚ)+1 ≤ (p t:ℚ)+2^m := by exact_mod_cast h
  have hpos : (0:ℚ)<p t := by exact_mod_cast (hp t (le_refl t)).pos
  have hrt : (1:ℚ)<p 0 := by exact_mod_cast (hp 0 (Nat.zero_le _)).one_lt
  rw [telescope t hp hs]
  apply (div_le_div_iff₀ hpos (by linarith)).mpr
  change ((p 0:ℚ)+1)*2^m*((p 0:ℚ)-1) ≤ ((p 0:ℚ)+1)*(p t:ℚ)
  nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0:ℚ) ≤ p 0+1)]

theorem chainValue_one_le {x : ℚ} (hx : (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ x = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)))) : 1 ≤ x := by
  obtain ⟨p,e,t,hp,_,rfl⟩ := hx
  apply Finset.one_le_prod
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hpi : (0:ℚ)<p i := by exact_mod_cast (hp i (by omega)).pos
  rw [le_div_iff₀ hpi]; linarith

/-- A single unrestricted dyadic prime chain has a uniform gap below every rational,
even as its first prime, length and all exponents vary. -/
theorem chain_gap (r : ℚ) : ∃ b < r, ∀ x, (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ x = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))) → x<r → x≤b := by
  classical
  by_cases hr : 1<r
  · have hr0 : 0<r := by linarith
    let A := r.num.natAbs
    let B := r.den
    have hA : 0<A := by
      have := Rat.num_pos.mpr hr0
      exact Int.natAbs_pos.mpr (ne_of_gt this)
    have hB : 0<B := r.den_pos
    have hAB : (A:ℚ)/B = r := by
      dsimp [A,B]
      have he : (r.num.natAbs:ℤ) = r.num := by rw [Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr hr0)]
      calc
        (r.num.natAbs:ℚ)/r.den = (r.num:ℚ)/r.den := by
          congr 1
          simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) he
        _ = r := Rat.num_div_den r
    choose bound hlt hbound using fun u => fixed_root_gap u A B hA hB
    let c := (1+r)/2
    have hc : 1<c := by dsimp [c]; linarith
    have hcr : c<r := by dsimp [c]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1+2/(c-1))
    let F := insert c ((Finset.range N).image bound)
    have cF : c∈F := Finset.mem_insert_self ..
    have Fpos : F.Nonempty := ⟨c,cF⟩
    refine ⟨F.max' Fpos, ?_, ?_⟩
    · obtain eq|hin := Finset.mem_insert.mp (F.max'_mem Fpos)
      · rwa [eq]
      · obtain ⟨u,_,he⟩ := Finset.mem_image.mp hin
        rw [←he, ←hAB]; exact hlt u
    · intro x hx hxlt
      obtain ⟨p,e,t,hp,hs,rfl⟩ := hx
      by_cases hsmall : p 0 < N
      · have hb := hbound (p 0) p e t rfl hp hs (hAB ▸ hxlt)
        exact hb.trans (Finset.le_max' F _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hsmall))))
      · have hrt : (1:ℚ)<p 0 := by exact_mod_cast (hp 0 (Nat.zero_le _)).one_lt
        have hbig : (N:ℚ) ≤ p 0 := by exact_mod_cast (le_of_not_gt hsmall)
        have hbound' : ((p 0:ℚ)+1)/((p 0:ℚ)-1) ≤ c := by
          apply (div_le_iff₀ (by linarith)).mpr
          have hj : 2/(c-1)<(p 0:ℚ)-1 := by linarith
          have hz := (div_lt_iff₀ (by linarith : 0<c-1)).mp hj
          linarith
        exact (root_bound t hp hs).trans (hbound'.trans (Finset.le_max' F _ cF))
  · refine ⟨r-1, by linarith, ?_⟩
    intro x hx h
    linarith [chainValue_one_le hx]

end SupplierChains
namespace SupplierChains
open Filter

/-- Add a bounded number of ordinary factors from a family finite above every level
greater than one to one unrestricted dyadic chain. -/
theorem decorated_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1<c → ∃ F : Finset ℚ, ∀ x, V x → c≤x → x∈F)
    (k : ℕ) (r : ℚ) :
    ∃ b<r, ∀ (v : ℚ) (T : Multiset ℚ), (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ v = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))) → T.card ≤ k →
      (∀ x ∈ T, V x ∧ 1≤x) → v*T.prod<r → v*T.prod≤b := by
  classical
  have upperProd (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1≤x ∧ x≤c) :
      T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons x T ih =>
      have hx := h x (Multiset.mem_cons_self ..)
      have hTail := fun y (hy : y ∈ T) => h y (Multiset.mem_cons_of_mem hy)
      have hpos := Multiset.one_le_prod fun y hy => (hTail y hy).1
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_le_mul hx.2 (ih hTail) (by linarith) (by linarith)
  induction k generalizing r with
  | zero =>
    obtain ⟨b,hb,h⟩ := chain_gap r
    refine ⟨b,hb,?_⟩
    intro v T hv ht hV hr
    have he := Multiset.card_eq_zero.mp (by omega : T.card=0)
    subst T
    simpa using h v hv (by simpa using hr)
  | succ k ih =>
    by_cases hr : 1<r
    · obtain ⟨b,hb,hbnd⟩ := chain_gap r
      let d := max 1 b
      have hdl : 1≤d := le_max_left ..
      have hdr : d<r := max_lt hr hb
      have lim : Tendsto (fun m : ℕ => d*(1+(m:ℚ)⁻¹)^(k+1)) atTop (nhds d) := by
        simpa using (tendsto_const_nhds (x := d)).mul
          (((tendsto_const_nhds (x := (1:ℚ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1))
      obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hdr))
      let c := 1+((max N 1:ℕ):ℚ)⁻¹
      have hc : 1<c := by
        have hn : (0:ℚ)<(max N 1:ℕ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr hn]
      have hcR : d*c^(k+1)<r := hN _ (le_max_left _ _)
      obtain ⟨W,hw⟩ := finiteAbove c hc
      choose bound blt bind using fun x : ℚ => ih (r/x)
      let F := insert (d*c^(k+1)) ((W.filter (c≤·)).image fun x => bound x*x)
      have base : d*c^(k+1)∈F := Finset.mem_insert_self ..
      have Fn : F.Nonempty := ⟨_,base⟩
      refine ⟨F.max' Fn, ?_, ?_⟩
      · obtain eq|hin := Finset.mem_insert.mp (F.max'_mem Fn)
        · rwa [eq]
        · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hin
          rw [←eq]
          have hl := (Finset.mem_filter.mp hx).2
          exact (lt_div_iff₀ (by linarith)).mp (blt x)
      · intro v T hv hcard hV hvr
        have hv1 := chainValue_one_le hv
        have hT1 := Multiset.one_le_prod fun y hy => (hV y hy).2
        by_cases ex : ∃ x∈T, c≤x
        · obtain ⟨x,hx,hcX⟩ := ex
          have hx0 : 0<x := by linarith
          have he : v*(T.erase x).prod*x=v*T.prod := by
            rw [←Multiset.cons_erase hx, Multiset.prod_cons]
            simp only [Multiset.erase_cons_head]
            ring
          have sub := bind x v (T.erase x) hv (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) ((lt_div_iff₀ hx0).mpr (he ▸ hvr))
          have hin : bound x*x∈F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hw x (hV x hx).1 hcX, hcX⟩))
          rw [←he]
          exact (mul_le_mul_of_nonneg_right sub hx0.le).trans (Finset.le_max' F _ hin)
        · have vb := hbnd _ hv ((le_mul_of_one_le_right (by linarith) hT1).trans_lt hvr)
          have vt := upperProd T c fun x hx => ⟨(hV x hx).2, le_of_not_ge (fun hh => ex ⟨x,hx,hh⟩)⟩
          have vld : v≤d := vb.trans (le_max_right _ _)
          exact (mul_le_mul vld (vt.trans (pow_le_pow_right₀ hc.le hcard)) (by linarith)
            (by linarith)).trans (Finset.le_max' F _ base)
    · refine ⟨r-1, by linarith, ?_⟩
      intro v T hv _ hV hvr
      have hh := one_le_mul_of_one_le_of_one_le (chainValue_one_le hv)
        (Multiset.one_le_prod fun x hx => (hV x hx).2)
      linarith

end SupplierChains

namespace SupplierChains
open Filter
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1 hiding H1 H2 main

private theorem block_finite_above (c : ℚ) (hc : 1 < c) : ∃ W : Finset ℚ, ∀ x, (∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) → c ≤ x → x ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + 2/(c-1))
    let I := Finset.range N
    refine ⟨(I ×ˢ I).image (fun v : ℕ × ℕ => (2:ℚ)^v.2 * (v.1+1) /
      ((2:ℚ)^v.2 * ((v.1:ℚ)-1)+1)), ?_⟩
    rintro x ⟨u,j,hu,hj,rfl⟩ hx
    have hb := hx.trans (block_bounds u j hu).2
    have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
    have hprod : (c-1) * ((u:ℚ)-1) ≤ 2 := (le_div_iff₀ (by linarith)).mp (by linarith)
    have hle : (u:ℚ)-1 ≤ 2/(c-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hprod])
    have huN : u < N := by exact_mod_cast (by linarith : (u:ℚ) < N)
    exact Finset.mem_image.mpr ⟨(u,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr huN, Finset.mem_range.mpr (by omega)⟩, rfl⟩

private theorem block_one {x : ℚ} (hx : (∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1))) : 1≤x := by
  obtain ⟨u,j,hu,_,rfl⟩ := hx
  exact (block_bounds u j hu).1

private theorem combined_gap (B : ℕ) (r : ℚ) :
    ∃ b<r, ∀ (v : ℚ) (T : Multiset ℚ), (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ v = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))) → T.card ≤ B →
    (∀ x∈T, (∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1))) → v*T.prod<r → v*T.prod≤b := by
  obtain ⟨b,hb,h⟩ := decorated_gap (fun x : ℚ => (∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1))) block_finite_above B r
  exact ⟨b,hb,fun v T hv hc hV => h v T hv hc (fun x hx => ⟨hV x hx,block_one (hV x hx)⟩)⟩

theorem exponent_with_one_chain (B : ℕ) : ∃ A : ℕ, ∀ (a : ℕ) (v : ℚ) (T W : Multiset ℚ),
    (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ v = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))) → T.card ≤ B → (∀ x ∈ T+W, (∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1))) →
    W.prod ≤ 1 + ((W.card:ℚ) + 1)⁻¹ →
    (1 + ((2:ℚ)^a)⁻¹) * ((v*T.prod)*W.prod) = 2 → a ≤ A := by
  have cutoff (b : ℚ) (hb : b < 2) : ∃ N : ℕ, 0 < N ∧ b * (1+(N:ℚ)⁻¹)^2 < 2 := by
    have hlim : Tendsto (fun m : ℕ => b * (1+(m:ℚ)⁻¹)^2) atTop (nhds b) := by
      simpa using (tendsto_const_nhds (x := b)).mul
        (((tendsto_const_nhds (x := (1:ℚ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow 2)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hb))
    exact ⟨max N 1, by omega, hN _ (le_max_left _ _)⟩
  obtain ⟨b,hb,hsmall⟩ := combined_gap B 2
  obtain ⟨N,hN,hcut⟩ := cutoff b hb
  obtain ⟨d,hd,hcombined⟩ := combined_gap (B+N) 2
  obtain ⟨M,hM,hcut'⟩ := cutoff d hd
  refine ⟨max M N, ?_⟩
  intro a v T W hv hcard values hrep heq

  have vt := fun x (hx : x∈T) => values x (Multiset.mem_add.mpr (Or.inl hx))
  have vw := fun x (hx : x∈W) => values x (Multiset.mem_add.mpr (Or.inr hx))
  have hT := Multiset.one_le_prod fun x hx => block_one (vt x hx)
  have hW := Multiset.one_le_prod fun x hx => block_one (vw x hx)
  have hv1 := chainValue_one_le hv
  have hvT := one_le_mul_of_one_le_of_one_le hv1 hT
  have hinv : 0 < ((2:ℚ)^a)⁻¹ := by positivity
  have hTW : (v*T.prod) * W.prod < 2 := by
    have hpos : 0 < (v*T.prod) * W.prod := mul_pos (by linarith) (by linarith)
    nlinarith [mul_pos hinv hpos]
  have hT2 : v*T.prod < 2 := (le_mul_of_one_le_right (by linarith) hW).trans_lt hTW
  by_contra! hlarge
  have hpow : a ≤ 2^a := (Nat.lt_two_pow_self (n := a)).le
  have ineg (K : ℕ) (hK : 0 < K) (hKa : K ≤ a) : 1+((2:ℚ)^a)⁻¹ ≤ 1+(K:ℚ)⁻¹ := by
    exact add_le_add_right (inv_anti₀ (by exact_mod_cast hK) (by exact_mod_cast hKa.trans hpow)) _
  by_cases hs : W.card ≤ N
  · have htw := hcombined v (T+W) hv (by rw [Multiset.card_add]; omega) values
      (by simpa only [Multiset.prod_add, mul_assoc] using hTW)
    rw [Multiset.prod_add, ←mul_assoc] at htw
    have hx := ineg M hM (by omega)
    have hge : 1 ≤ 1+(M:ℚ)⁻¹ := le_add_of_nonneg_right (by positivity)
    have hle := mul_le_mul hx htw (by positivity : 0 ≤ (v*T.prod) * W.prod) (by positivity)
    have hd0 : 0 ≤ d := le_trans (by positivity : 0 ≤ (v*T.prod) * W.prod) htw
    nlinarith only [hle,heq,hcut',mul_nonneg hd0 (mul_nonneg (sub_nonneg.mpr hge) (by positivity : 0 ≤ 1+(M:ℚ)⁻¹))]
  · have htb := hsmall v T hv hcard vt hT2
    have hx := ineg N hN (by omega)
    have hnq : 0 < (N:ℚ) := by exact_mod_cast hN
    have hy : W.prod ≤ 1+(N:ℚ)⁻¹ := hrep.trans
      (add_le_add_right (inv_anti₀ hnq (by exact_mod_cast (by omega : N ≤ W.card+1))) _)
    have hle := mul_le_mul hx (mul_le_mul htb hy (by linarith) (by linarith)) (by positivity) (by positivity)
    nlinarith only [hle,heq,hcut]

end SupplierChains
namespace SupplierChains

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1
  hiding H1 H2 main

private theorem path_set_product (p e : ℕ → ℕ) (t : ℕ)
    (hp : ∀ i ≤ t, (p i).Prime) (hs : ∀ i < t, 0<e i ∧ p (i+1)+1=2^(e i)*p i) :
    (∏ r ∈ (Finset.range (t+1)).image p, (1+(r:ℚ)⁻¹)) = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ)) := by
  have step (i : ℕ) (hi : i<t) : p i < p (i+1) := by
    have hr := (hp i hi.le).one_lt
    have he := hs i hi
    have low := Nat.mul_le_mul_right (p i) (Nat.one_lt_two_pow (by omega : e i ≠ 0))
    omega
  have inc {i j : ℕ} (hij : i<j) (hj : j≤t) : p i<p j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : i=j
      · subst i; exact step j (by omega)
      · exact (ih (by omega) (by omega)).trans (step j (by omega))
  have inj : Set.InjOn p (Finset.range (t+1) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact le_antisymm (le_of_not_gt (fun h => (inc h (by omega)).ne eq.symm))
      (le_of_not_gt (fun h => (inc h (by omega)).ne eq))
  rw [Finset.prod_image inj]
  apply Finset.prod_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hz : (p i:ℚ) ≠ 0 := by exact_mod_cast (hp i (by omega)).ne_zero
  field_simp

theorem exponent_of_path_cover (K : ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n → 2 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, S.card+3≤p) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, p i ∈ P) ∧
      (∀ i < t, 0<e i ∧ p (i+1)+1=2^(e i)*p i) ∧
      let R := P \ (Finset.range (t+1)).image p
      (R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r)).card ≤ K) → padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := exponent_with_one_chain K
  refine ⟨A, ?_⟩
  intro n S hu h2 hS hadm P hcover
  obtain ⟨p,e,t,hmem,hs,hcnt⟩ := hcover
  let L := (Finset.range (t+1)).image p
  let R := P \ L
  have hP (q : ℕ) (hq : q∈P) : q.Prime ∧ q ≠ 2 := by
    have h := (Finset.mem_filter.mp hq).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h), Finset.ne_of_mem_erase h⟩
  have hpr (i : ℕ) (hi : i≤t) := (hP _ (hmem i hi)).1
  have sub : L⊆P := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact hmem i (by have := Finset.mem_range.mp hi; omega)
  obtain ⟨T,hT,vT,eqT⟩ := prime_blocks R (fun q hq => hP q ((Finset.mem_sdiff.mp hq).1))
  let W := S.val.map (fun q => 1+(((q^n.factorization q : ℕ):ℚ))⁻¹)
  obtain ⟨hW,vW⟩ := repeated_blocks hu.2.ne' S hS hadm
  let v := (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))
  have hv : (∃ (p e : ℕ → ℕ) (t : ℕ), (∀ i ≤ t, (p i).Prime) ∧ (∀ i < t, 0<e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧ v = (∏ i ∈ Finset.range (t+1), ((p i:ℚ)+1)/(p i:ℚ))) := ⟨p,e,t,hpr,hs,rfl⟩
  refine hA (padicValNat 2 n) v T W hv (hT.trans hcnt) ?_ hW ?_
  · intro x hx; exact (Multiset.mem_add.mp hx).elim (vT x) (vW x)
  · have hprod : v*T.prod = ∏ r ∈ P, (1+(r:ℚ)⁻¹) := by
      rw [eqT, ←show (∏ r ∈ L, (1+(r:ℚ)⁻¹)) = v from path_set_product p e t hpr hs, mul_comm]
      exact Finset.prod_sdiff sub
    rw [hprod]
    exact odd_balance hu h2 S hS

end SupplierChains

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1

/-- Bound successors that use a repeated prime together with a large simple child. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    (Q.filter (fun q => (∃ r ∈ Q, r ∣ q+1) ∧ ∃ z ∈ S, z ∣ q+1)).card ≤ D

/-- After allowing the bounded number of repeated-prime links, remove one variable dyadic
path. Bound the ordinary doubling roots among the remaining simple primes. -/
def H2 : Prop :=
  ∀ B D : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    (Q.filter (fun q => (∃ r ∈ Q, r ∣ q+1) ∧ ∃ z ∈ S, z ∣ q+1)).card ≤ D →
    ∃ (p e : ℕ → ℕ) (t : ℕ),
      (∀ i ≤ t, p i ∈ P) ∧
      (∀ i < t, 0 < e i ∧ p (i+1)+1 = 2^(e i)*p i) ∧
      let R := P \ (Finset.range (t+1)).image p
      (R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  classical
  intro hkernel hcover B
  obtain ⟨D,hD⟩ := hkernel B
  obtain ⟨K,hK⟩ := hcover B D
  obtain ⟨A,hA⟩ := SupplierChains.exponent_of_path_cover K
  refine ⟨A+1, ?_⟩
  intro n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall extra hfloor P Q terminals hterm
  have hk := hD n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor hterm
  have hc := hK n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor hterm hk
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  have hex := hA n S hu htwo hS (fun p hp => (hadm p hp).2) hc
  have hsub : Q.filter (fun q => ∃ r∈Q, r∣q+1 ∧ 4*r≤q+1) ⊆
      n.primeFactors.filter (fun p => p≠2) := by
    intro q hq
    have hsimp : q∈P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    exact Finset.mem_filter.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hsimp).1).symm
  have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hu
  exact (Finset.card_le_card hsub).trans (hcard.trans (Nat.add_le_add_right hex 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1

