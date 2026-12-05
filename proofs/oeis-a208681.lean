import OMAStatements.S_oeis_a208681
import Mathlib

namespace SinSec

open PowerSeries

/-- `exp (r x)` -/
noncomputable def E (r : ℚ) : ℚ⟦X⟧ := rescale r (exp ℚ)

lemma E_mul (r t : ℚ) : E r * E t = E (r + t) := exp_mul_exp_eq_exp_add r t

lemma E_zero : E 0 = 1 := by
  ext n; simp [E]

lemma E_coeff (r : ℚ) (n : ℕ) : coeff n (E r) = r ^ n / n.factorial := by
  simp [E, coeff_rescale, coeff_exp, div_eq_mul_inv]

lemma E_npow (r : ℚ) (n : ℕ) : E (n * r) = E r ^ n := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih => rw [pow_succ, ← ih, E_mul]; congr 1; push_cast; ring

/-- `sinh (r x)` -/
noncomputable def sh (r : ℤ) : ℚ⟦X⟧ := C (1/2 : ℚ) * (E r - E (-r))

/-- `-4 sinh² x` -/
noncomputable def u : ℚ⟦X⟧ := 2 - E 2 - E (-2)

noncomputable def L : Submodule ℤ ℚ⟦X⟧ := Submodule.span ℤ (Set.range sh)

lemma u_sh (r : ℤ) : u * sh r = (2:ℤ) • sh r - sh (r+2) - sh (r-2) := by
  unfold u sh
  have h1 := E_mul 2 r
  have h2 := E_mul 2 (-r)
  have h3 := E_mul (-2) r
  have h4 := E_mul (-2) (-r)
  have e1 : ((r+2 : ℤ) : ℚ) = 2 + r := by push_cast; ring
  have e2 : -((r+2 : ℤ) : ℚ) = -2 + -r := by push_cast; ring
  have e3 : ((r-2 : ℤ) : ℚ) = -2 + r := by push_cast; ring
  have e4 : -((r-2 : ℤ) : ℚ) = 2 + -r := by push_cast; ring
  rw [e2, e4, e1, e3, ← h1, ← h2, ← h3, ← h4, zsmul_eq_mul]
  push_cast
  ring

lemma mulu {H : ℚ⟦X⟧} (hH : H ∈ L) : u * H ∈ L := by
  refine Submodule.span_induction (p := fun H _ => u * H ∈ L) ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨r, rfl⟩
    have hs : ∀ t, sh t ∈ L := fun t => Submodule.subset_span ⟨t, rfl⟩
    rw [u_sh]
    exact L.sub_mem (L.sub_mem (L.smul_mem _ (hs _)) (hs _)) (hs _)
  · rw [mul_zero]; exact L.zero_mem
  · intro x y _ _ hx hy; rw [mul_add]; exact L.add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact L.smul_mem _ hx

/-- the sequence attached to a series -/
noncomputable def c (H : ℚ⟦X⟧) (N : ℕ) : ℚ := (-1) ^ N * ((2*N-1).factorial * coeff (2*N-1) H)

lemma c_sh (r : ℤ) (N : ℕ) (hN : 0 < N) : c (sh r) N = (((-1) ^ N * r ^ (2*N-1) : ℤ) : ℚ) := by
  unfold c sh
  rw [coeff_C_mul, map_sub, E_coeff, E_coeff]
  have hf : ((2*N-1).factorial : ℚ) ≠ 0 := by positivity
  have ho : Odd (2*N-1) := ⟨N-1, by omega⟩
  rw [ho.neg_pow]
  push_cast
  field_simp
  ring

lemma int_cong (p k n i : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) (r : ℤ) :
    ((p:ℤ) ^ k) ∣ (-1) ^ (n * p ^ k + i) * r ^ (2 * (n * p ^ k + i) - 1) -
      (-1) ^ (n * p ^ (k-1) + i) * r ^ (2 * (n * p ^ (k-1) + i) - 1) := by
  set N' := n * p ^ (k-1) + i with hN'
  have hpp : 0 < p ^ (k-1) := pow_pos hp.pos _
  have hlt : k - 1 < p ^ (k-1) := Nat.lt_pow_self hp.one_lt
  have hle : p ^ (k-1) ≤ N' := le_trans (Nat.le_mul_of_pos_left _ hn) (Nat.le_add_right _ _)
  have hN : n * p ^ k + i = N' + (p ^ k).totient * n := by
    rw [Nat.totient_prime_pow hp hk, hN']
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  set φ := (p ^ k).totient with hφ
  rw [hN, show 2 * (N' + φ * n) - 1 = (2 * N' - 1) + 2 * (φ * n) by omega]
  have e : (-1 : ℤ) ^ (N' + φ * n) * r ^ ((2 * N' - 1) + 2 * (φ * n)) -
      (-1) ^ N' * r ^ (2 * N' - 1) =
      (-1) ^ N' * r ^ (2 * N' - 1) * (((-(r^2)) ^ φ) ^ n - 1) := by
    rw [← pow_mul, neg_pow (r^2), pow_add, pow_add, ← pow_mul]; ring
  rw [e]
  by_cases h : (p : ℤ) ∣ r
  · refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_pow_of_dvd h _)
  · refine Dvd.dvd.mul_left ?_ _
    have hc : IsCoprime (-(r^2)) ((p ^ k : ℕ) : ℤ) := by
      push_cast
      rw [IsCoprime.neg_left_iff]
      refine IsCoprime.pow ?_
      rw [isCoprime_comm]
      exact (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2 h
    have ht : (-(r^2)) ^ φ ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      obtain ⟨x, y, hxy⟩ := hc
      have h1 : ((-(r^2) : ℤ) : ZMod (p^k)) * ((x : ℤ) : ZMod (p^k)) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod (p^k)) hxy
        rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast (p^k : ℕ), ZMod.natCast_self,
          mul_zero, add_zero, Int.cast_one] at this
        rw [mul_comm]; exact this
      let v : (ZMod (p^k))ˣ := Units.mkOfMulEqOne _ _ h1
      have h2 := congrArg (Units.val) (ZMod.pow_totient v)
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
      rw [Int.cast_pow, Int.cast_one]
      exact h2
    have h2 := (ht.pow n).symm
    rw [one_pow] at h2
    have h3 := h2.dvd
    rw [Nat.cast_pow] at h3
    exact h3

lemma L_cong {H : ℚ⟦X⟧} (hH : H ∈ L) (p k n i : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) :
    ∃ z : ℤ, c H (n * p ^ k + i) - c H (n * p ^ (k-1) + i) = (((p:ℤ) ^ k * z : ℤ) : ℚ) := by
  have hadd : ∀ x y N, c (x + y) N = c x N + c y N := by
    intro x y N; unfold c; rw [map_add]; ring
  refine Submodule.span_induction (p := fun H _ =>
    ∃ z : ℤ, c H (n * p ^ k + i) - c H (n * p ^ (k-1) + i) = (((p:ℤ) ^ k * z : ℤ) : ℚ)) ?_ ?_ ?_ ?_ hH
  · rintro _ ⟨r, rfl⟩
    obtain ⟨z, hz⟩ := int_cong p k n i hp hn hk r
    refine ⟨z, ?_⟩
    have p1 : 0 < p ^ k := pow_pos hp.pos _
    have p2 : 0 < p ^ (k-1) := pow_pos hp.pos _
    rw [c_sh _ _ (by positivity), c_sh _ _ (by positivity), ← hz]
    push_cast; ring
  · exact ⟨0, by simp [c]⟩
  · rintro x y _ _ ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨z + z', ?_⟩
    rw [hadd, hadd]
    push_cast at hz hz' ⊢
    linear_combination hz + hz'
  · rintro t x _ ⟨z, hz⟩
    refine ⟨t * z, ?_⟩
    have hs : ∀ N, c (t • x) N = t * c x N := by
      intro N; unfold c; rw [zsmul_eq_mul, ← map_intCast (C : ℚ →+* ℚ⟦X⟧) t, coeff_C_mul]; ring
    rw [hs, hs]
    push_cast at hz ⊢
    linear_combination (t:ℚ) * hz

/-- If `2 F (E m + E (-m)) = E 2 - E (-2)` with `E m + E (-m) = (E 1 + E (-1)) (1 + u W)`,
then low coefficients of `F` agree with those of an element of `L`. -/
lemma approx (m : ℚ) (F W : ℚ⟦X⟧) (hF : 2 * F * (E m + E (-m)) = E 2 - E (-2))
    (hm : E m + E (-m) = (E 1 + E (-1)) * (1 + u * W))
    (hW : ∀ H ∈ L, W * H ∈ L) (M : ℕ) :
    ∃ G ∈ L, ∀ d < M, coeff d F = coeff d G := by
  have hne : E 1 + E (-1) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [map_add, E_coeff, E_coeff] at this
    norm_num at this
  have e2 : E 2 - E (-2) = (E 1 + E (-1)) * (E 1 - E (-1)) := by
    have h1 := E_mul 1 1
    have h2 := E_mul (-1) (-1)
    norm_num at h1 h2
    rw [← h1, ← h2]; ring
  have hFV : F * (1 + u * W) = sh 1 := by
    have h1 : 2 * (F * (1 + u * W)) = E 1 - E (-1) := by
      apply mul_left_cancel₀ hne
      rw [← e2, ← hF, hm]; ring
    unfold sh
    push_cast
    rw [← h1]
    have : (C (1/2 : ℚ) : ℚ⟦X⟧) * 2 = 1 := by
      rw [show (2 : ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
    rw [← mul_assoc, this, one_mul]
  refine ⟨sh 1 * ∑ i ∈ Finset.range M, (-(u * W)) ^ i, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine L.sum_mem fun i hi => ?_
    clear hi
    induction i with
    | zero => rw [pow_zero, mul_one]; exact Submodule.subset_span ⟨1, rfl⟩
    | succ i ih =>
      rw [pow_succ, show sh 1 * ((-(u*W)) ^ i * -(u * W)) = -(u * (W * (sh 1 * (-(u*W)) ^ i))) by ring]
      exact L.neg_mem (mulu (hW _ ih))
  · have hg := mul_neg_geom_sum (-(u * W)) M
    rw [sub_neg_eq_add] at hg
    have hd : (1 + u * W) * (F - sh 1 * ∑ i ∈ Finset.range M, (-(u * W)) ^ i) =
        sh 1 * (-(u*W)) ^ M := by
      linear_combination hFV - sh 1 * hg
    have hu0 : constantCoeff u = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      unfold u
      rw [map_sub, map_sub, E_coeff, E_coeff, show (2 : ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, coeff_C]
      norm_num
    have hX : (X : ℚ⟦X⟧) ∣ -(u * W) := by rw [X_dvd_iff]; simp [hu0]
    have hunit : IsUnit (1 + u * W) := by
      rw [isUnit_iff_constantCoeff]; simp [hu0]
    have hdvd : (X : ℚ⟦X⟧) ^ M ∣ (1 + u * W) * (F - sh 1 * ∑ i ∈ Finset.range M, (-(u * W)) ^ i) := by
      rw [hd]; exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX M) _
    rw [hunit.dvd_mul_left, X_pow_dvd_iff] at hdvd
    intro d hd'
    have := hdvd d hd'
    rwa [map_sub, sub_eq_zero] at this

lemma sum_pairs (g : ℕ → ℚ) (n : ℕ) : ∑ j ∈ Finset.range (2*n), g j =
    ∑ k ∈ Finset.range n, (g (2*k) + g (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- egf of the sequence, up to signs -/
noncomputable def F (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun t => if Odd t then (-1) ^ ((t+1)/2 + 1) * (a ((t+1)/2) : ℚ) / t.factorial else 0

lemma F_eq (m : ℚ) (a : ℕ → ℤ) (ha : ∀ n, 0 < n → ∑ k ∈ Finset.range n,
      (-(m^2)) ^ k * ((2*n-1).choose (2*k) : ℚ) * (a (n-k) : ℚ) = (-4) ^ (n-1)) :
    2 * F a * (E m + E (-m)) = E 2 - E (-2) := by
  ext t
  rw [mul_assoc, show (2 : ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, coeff_C_mul, mul_comm (F a), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub, E_coeff, E_coeff]
  simp only [map_add, E_coeff, F, coeff_mk]
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · rw [(even_two_mul n).neg_pow, sub_self, Finset.sum_eq_zero, mul_zero]
    intro j hj
    have hj' : j ≤ 2 * n := by simpa [Nat.lt_succ_iff] using hj
    by_cases ho : Odd (2 * n - j)
    · have : Odd j := by
        rcases ho with ⟨d, hd⟩
        exact ⟨n - d - 1, by omega⟩
      rw [this.neg_pow]; ring
    · rw [if_neg ho, mul_zero]
  · have hn := ha (n+1) (by omega)
    rw [show (2 * n + 1).succ = 2 * (n+1) by rw [Nat.succ_eq_add_one]; ring, sum_pairs]
    have ho : Odd (2*n+1) := ⟨n, rfl⟩
    rw [ho.neg_pow]
    have hterm : ∀ k ∈ Finset.range (n+1),
        ((m ^ (2*k) / ((2*k).factorial : ℚ) + (-m) ^ (2*k) / ((2*k).factorial : ℚ)) *
          (if Odd (2*n+1-2*k) then (-1) ^ ((2*n+1-2*k+1)/2 + 1) * (a ((2*n+1-2*k+1)/2) : ℚ) /
            ((2*n+1-2*k).factorial : ℚ) else 0) +
         (m ^ (2*k+1) / ((2*k+1).factorial : ℚ) + (-m) ^ (2*k+1) / ((2*k+1).factorial : ℚ)) *
          (if Odd (2*n+1-(2*k+1)) then (-1) ^ ((2*n+1-(2*k+1)+1)/2 + 1) *
            (a ((2*n+1-(2*k+1)+1)/2) : ℚ) / ((2*n+1-(2*k+1)).factorial : ℚ) else 0)) =
        (2 * (-1) ^ n / ((2*n+1).factorial : ℚ)) *
          ((-(m^2)) ^ k * ((2*(n+1)-1).choose (2*k) : ℚ) * (a (n+1-k) : ℚ)) := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have o1 : Odd (2*n+1-2*k) := ⟨n-k, by omega⟩
      have o2 : ¬ Odd (2*n+1-(2*k+1)) := by
        rw [Nat.not_odd_iff_even]; exact ⟨n-k, by omega⟩
      rw [if_pos o1, if_neg o2, mul_zero, add_zero, (even_two_mul k).neg_pow,
        show (2*n+1-2*k+1)/2 = n+1-k by omega, show 2*(n+1)-1 = 2*n+1 by omega]
      have hch : ((2*n+1).choose (2*k) : ℚ) * ((2*k).factorial * (2*n+1-2*k).factorial) =
          (2*n+1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show 2*k ≤ 2*n+1 by omega)
        rw [← mul_assoc]; exact_mod_cast this
      have hs : (-1 : ℚ) ^ (n+1-k+1) = (-1) ^ n * (-1) ^ k := by
        have hg : ∀ k d : ℕ, (-1 : ℚ) ^ (d + 1 + 1) = (-1) ^ (k + d) * (-1) ^ k := by
          intro k d
          have h1 : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
          rw [pow_succ, pow_succ, pow_add]
          linear_combination (-(-1 : ℚ) ^ d) * h1
        have := hg k (n - k)
        rwa [show k + (n - k) = n by omega, show n - k + 1 + 1 = n + 1 - k + 1 by omega] at this
      rw [hs, neg_pow (m^2), ← pow_mul, ← hch]
      have f1 : ((2*k).factorial : ℚ) ≠ 0 := by positivity
      have f2 : ((2*n+1-2*k).factorial : ℚ) ≠ 0 := by positivity
      have f3 : ((2*n+1).choose (2*k) : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show 2*k ≤ 2*n+1 by omega)
        positivity
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hn, Nat.add_sub_cancel]
    have f3 : ((2*n+1).factorial : ℚ) ≠ 0 := by positivity
    have h4 : (-4 : ℚ) ^ n = (-1) ^ n * 2 ^ (2*n) := by
      rw [pow_mul, ← mul_pow]; norm_num
    have h1 : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [h4]
    field_simp
    rw [pow_succ]
    linear_combination (4 * 2 ^ (2*n)) * h1

lemma gauss (m : ℚ) (a : ℕ → ℤ) (ha : ∀ n, 0 < n → ∑ k ∈ Finset.range n,
      (-(m^2)) ^ k * ((2*n-1).choose (2*k) : ℚ) * (a (n-k) : ℚ) = (-4) ^ (n-1))
    (W : ℚ⟦X⟧) (hm : E m + E (-m) = (E 1 + E (-1)) * (1 + u * W))
    (hW : ∀ H ∈ L, W * H ∈ L) (i p n k : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k + i) ≡ a (n * p ^ (k-1) + i) [ZMOD (p:ℤ) ^ k] := by
  obtain ⟨G, hG, hGF⟩ := approx m (F a) W (F_eq m a ha) hm hW
    (2 * (n * p ^ k + i) + 2 * (n * p ^ (k-1) + i))
  have p1 : 0 < n * p ^ k := Nat.mul_pos hn (pow_pos hp.pos _)
  have p2 : 0 < n * p ^ (k-1) := Nat.mul_pos hn (pow_pos hp.pos _)
  have hc : ∀ N, 0 < N → 2 * N - 1 < 2 * (n * p ^ k + i) + 2 * (n * p ^ (k-1) + i) →
      c G N = -(a N : ℚ) := by
    intro N hN hlt
    unfold c
    rw [← hGF _ hlt, F, coeff_mk, if_pos ⟨N-1, by omega⟩, show (2*N-1+1)/2 = N by omega, pow_succ]
    have f : ((2*N-1).factorial : ℚ) ≠ 0 := by positivity
    have h1 : (-1 : ℚ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (-(a N : ℚ)) * h1
  obtain ⟨z, hz⟩ := L_cong hG p k n i hp hn hk
  rw [hc _ (by omega) (by omega), hc _ (by omega) (by omega)] at hz
  rw [Int.modEq_iff_dvd]
  refine ⟨z, ?_⟩
  have : ((a (n * p ^ (k-1) + i) - a (n * p ^ k + i) : ℤ) : ℚ) = (((p:ℤ) ^ k * z : ℤ) : ℚ) := by
    rw [← hz]; push_cast; ring
  exact_mod_cast this

end SinSec

namespace SinSec
open OMA.S_oeis_a208681

lemma rec' (n : ℕ) (hn : 0 < n) : ∑ k ∈ Finset.range n,
      (-((9:ℚ)^2)) ^ k * ((2*n-1).choose (2*k) : ℚ) * (a (n-k) : ℚ) = (-4) ^ (n-1) := by
  rcases n with _ | _ | n
  · omega
  · simp [a]
  · have h := a.eq_3 n
    rw [Finset.sum_range_succ] at h
    simp only [lt_irrefl, dite_false, mul_zero, add_zero, show n + 1 + 1 = n + 2 from rfl] at h
    rw [Finset.sum_range_succ', Nat.sub_zero, h]
    rw [Finset.sum_congr rfl (g := fun j => (-81 : ℤ) ^ (j+1) * ((2*(n+2)-1).choose (2*(j+1)) : ℤ) *
      a (n+2-(j+1)))]
    · push_cast
      rw [show (-((9:ℚ)^2)) = -81 by norm_num]
      simp
    · intro j hj
      have : j < n + 1 := Finset.mem_range.1 hj
      rw [dif_pos (by omega)]

end SinSec

open SinSec PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208681.main := by
  intro i p n k hp hn hk
  refine gauss 9 _ rec' (-10 + 15 * u - 7 * u ^ 2 + u ^ 3) ?_ ?_ i p n k hp hn hk
  · have hxy : E 1 * E (-1) = 1 := by rw [E_mul]; norm_num [E_zero]
    have x2 : E 2 = E 1 ^ 2 := by rw [← E_npow]; norm_num
    have y2 : E (-2) = E (-1) ^ 2 := by rw [← E_npow]; norm_num
    have xm : E 9 = E 1 ^ 9 := by rw [← E_npow]; norm_num
    have ym : E (-9) = E (-1) ^ 9 := by rw [← E_npow]; norm_num
    unfold u
    rw [x2, y2, xm, ym]
    generalize E 1 = x at *
    generalize E (-1) = y at *
    linear_combination ((-6)*x^4*y^3 + (-6)*x^3*y^4 + (-3)*x^2*y^3 + (-4)*x^2*y^5 + (-3)*x^3*y^2 + (-4)*x^5*y^2 + (3)*x^2*y^1 + (-1)*x^4*y^1 + (-4)*x^6*y^1 + (3)*x^1*y^2 + (-1)*x^1*y^4 + (-4)*x^1*y^6 + (1)*x^0*y^1 + (2)*x^0*y^3 + (-3)*x^0*y^5 + (-1)*x^0*y^7 + (1)*x^1*y^0 + (2)*x^3*y^0 + (-3)*x^5*y^0 + (-1)*x^7*y^0) * hxy
  · intro H hH
    have h1 := mulu hH
    have h2 := mulu h1
    have h3 := mulu h2
    rw [show (-10 + 15 * u - 7 * u ^ 2 + u ^ 3) * H = (-10:ℤ) • H + (15:ℤ) • (u * H) +
      (-7:ℤ) • (u * (u * H)) + u * (u * (u * H)) by simp only [zsmul_eq_mul]; push_cast; ring]
    exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ hH) (L.smul_mem _ h1)) (L.smul_mem _ h2)) h3
