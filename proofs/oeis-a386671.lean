import OMAStatements.S_oeis_a386671
import Mathlib

namespace OMA.R8A386671

open OMA.S_oeis_a386671

theorem sq_mod_four (x : ℤ) : (x ^ 2 % 4 = 0 ∧ x % 2 = 0) ∨ (x ^ 2 % 4 = 1 ∧ x % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    refine ⟨?_, h⟩
    obtain ⟨t, rfl⟩ : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero h
    have e : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [e]
    exact Int.mul_emod_right 4 (t ^ 2)
  · right
    refine ⟨?_, h⟩
    have hx : x = 2 * (x / 2) + 1 := by omega
    have e : x ^ 2 = 1 + 4 * ((x / 2) ^ 2 + x / 2) := by
      rw [hx]
      have : (2 * (x / 2) + 1) / 2 = x / 2 := by omega
      rw [this]
      ring
    rw [e, Int.add_mul_emod_self_left]
    norm_num

theorem seg_parity {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) :
    ((v.1 % 2 = 1 ∧ v.2 % 2 = 0) ∨ (v.1 % 2 = 0 ∧ v.2 % 2 = 1)) ∧ (k : ℤ) % 2 = 1 := by
  obtain ⟨hn, _, _, hg⟩ := h
  have ha := sq_mod_four v.1
  have hb := sq_mod_four v.2
  have hk := sq_mod_four (k : ℤ)
  have hnot : ¬ (v.1 % 2 = 0 ∧ v.2 % 2 = 0) := by
    rintro ⟨e1, e2⟩
    have d1 : (2 : ℤ) ∣ v.1 := Int.dvd_of_emod_eq_zero e1
    have d2 : (2 : ℤ) ∣ v.2 := Int.dvd_of_emod_eq_zero e2
    have := Int.dvd_gcd d1 d2
    rw [hg] at this
    norm_num at this
  omega

theorem sum_odd_list (L : List ℤ) (h : ∀ x ∈ L, x % 2 = 1) :
    L.sum % 2 = (L.length : ℤ) % 2 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    push_cast
    omega

theorem walk_even {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : Even l.length := by
  obtain ⟨_, hseg, _, hs1, hs2⟩ := hw
  have hodd : ∀ x ∈ l.map (fun v : ℤ × ℤ => v.1 + v.2), x % 2 = 1 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have := (seg_parity (hseg v hv)).1
    omega
  have hsum := sum_odd_list _ hodd
  rw [List.length_map, List.sum_map_add, hs1, hs2] at hsum
  rw [Nat.even_iff]
  omega

theorem congr_symm {v w : ℤ × ℤ} (h : Congr v w) : Congr w v := by
  unfold Congr at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- Two lattice vectors of the same squared length `K` with `K ∣ x1*y2 - y1*x2` are congruent. -/
theorem congr_of_dvd (x1 y1 x2 y2 K : ℤ) (hK : 0 < K) (h1 : x1 ^ 2 + y1 ^ 2 = K)
    (h2 : x2 ^ 2 + y2 ^ 2 = K) (hd : K ∣ x1 * y2 - y1 * x2) : Congr (x1, y1) (x2, y2) := by
  obtain ⟨m, hm⟩ := hd
  have hKne : K ≠ 0 := ne_of_gt hK
  have key : (x1 * y2 - y1 * x2) ^ 2 + (x1 * x2 + y1 * y2) ^ 2 = K ^ 2 := by
    linear_combination (x2 ^ 2 + y2 ^ 2) * h1 + K * h2
  rw [hm] at key
  have hm2 : m ^ 2 ≤ 1 := by
    have h3 : K ^ 2 * m ^ 2 ≤ K ^ 2 * 1 := by nlinarith [sq_nonneg (x1 * x2 + y1 * y2)]
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by
    have : -1 ≤ m ∧ m ≤ 1 := by constructor <;> nlinarith
    omega
  unfold Congr
  rcases hm' with rfl | rfl | rfl
  · have hs2 : (x1 * x2 + y1 * y2) ^ 2 = 0 := by linear_combination key
    have hs : x1 * x2 + y1 * y2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs2
    have e1 : x1 * K = (-y2) * K := by linear_combination (-x1) * h2 + x2 * hs + y2 * hm
    have e2 : y1 * K = x2 * K := by linear_combination (-x2) * hm + y2 * hs + (-y1) * h2
    have f1 := mul_right_cancel₀ hKne e1
    have f2 := mul_right_cancel₀ hKne e2
    right
    simp only [f1, f2, abs_neg]
    exact ⟨trivial, trivial⟩
  · have hs2 : (x1 * x2 + y1 * y2) ^ 2 = K ^ 2 := by linear_combination key
    have e1 : x1 * K = x2 * (x1 * x2 + y1 * y2) := by linear_combination (-x1) * h2 + y2 * hm
    have e2 : y1 * K = y2 * (x1 * x2 + y1 * y2) := by linear_combination (-y1) * h2 + (-x2) * hm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hs | hs
    · rw [hs] at e1 e2
      have f1 := mul_right_cancel₀ hKne e1
      have f2 := mul_right_cancel₀ hKne e2
      left
      simp only [f1, f2]
      exact ⟨trivial, trivial⟩
    · rw [hs] at e1 e2
      have f1 : x1 * K = (-x2) * K := by linear_combination e1
      have f2 : y1 * K = (-y2) * K := by linear_combination e2
      have g1 := mul_right_cancel₀ hKne f1
      have g2 := mul_right_cancel₀ hKne f2
      left
      simp only [g1, g2, abs_neg]
      exact ⟨trivial, trivial⟩
  · have hs2 : (x1 * x2 + y1 * y2) ^ 2 = 0 := by linear_combination key
    have hs : x1 * x2 + y1 * y2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs2
    have e1 : x1 * K = y2 * K := by linear_combination (-x1) * h2 + x2 * hs + y2 * hm
    have e2 : y1 * K = (-x2) * K := by linear_combination (-x2) * hm + y2 * hs + (-y1) * h2
    have f1 := mul_right_cancel₀ hKne e1
    have f2 := mul_right_cancel₀ hKne e2
    right
    simp only [f1, f2, abs_neg]
    exact ⟨trivial, trivial⟩

/-- An abstract identity: if `z w = K` for the four pairs, with `z4 = -(z1+z2+z)` and
`w4 = -(w1+w2+w)`, then `K (z1+z2) (z+z1) (z+z2) = 0`. -/
theorem key_identity {R : Type} [CommRing R] (z1 z2 z w1 w2 w K : R) (e1 : z1 * w1 = K)
    (e2 : z2 * w2 = K) (e3 : z * w = K) (e4 : (z1 + z2 + z) * (w1 + w2 + w) = K) :
    K * (z1 + z2) * ((z + z1) * (z + z2)) = 0 := by
  linear_combination (z1 * z2 * (-(z1 + z2 + z))) * e3 + (z * z2 * (-(z1 + z2 + z))) * e1 +
    (z * z1 * (-(z1 + z2 + z))) * e2 + (z * z1 * z2) * e4

theorem cplx_eq_zero (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * Complex.I = 0) : x = 0 ∧ y = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  exact ⟨hr, hi⟩

theorem cplx_norm (x y K : ℤ) (h : x ^ 2 + y ^ 2 = K) :
    ((x : ℂ) + (y : ℂ) * Complex.I) * ((x : ℂ) - (y : ℂ) * Complex.I) = (K : ℂ) := by
  have h' : ((x : ℂ)) ^ 2 + ((y : ℂ)) ^ 2 = (K : ℂ) := by exact_mod_cast h
  linear_combination h' - (y : ℂ) ^ 2 * Complex.I_sq

/-- Four vectors of the same length summing to zero pair off into opposite vectors. -/
theorem four_lemma (a b c d p q K : ℤ) (hK : K ≠ 0) (h1 : a ^ 2 + b ^ 2 = K)
    (h2 : c ^ 2 + d ^ 2 = K) (h3 : p ^ 2 + q ^ 2 = K)
    (h4 : (a + c + p) ^ 2 + (b + d + q) ^ 2 = K) (hne : ¬ (a + c = 0 ∧ b + d = 0)) :
    (p + a = 0 ∧ q + b = 0) ∨ (p + c = 0 ∧ q + d = 0) := by
  have e1 := cplx_norm a b K h1
  have e2 := cplx_norm c d K h2
  have e3 := cplx_norm p q K h3
  have e4 := cplx_norm (a + c + p) (b + d + q) K h4
  have key := key_identity ((a : ℂ) + (b : ℂ) * Complex.I) ((c : ℂ) + (d : ℂ) * Complex.I)
    ((p : ℂ) + (q : ℂ) * Complex.I) ((a : ℂ) - (b : ℂ) * Complex.I)
    ((c : ℂ) - (d : ℂ) * Complex.I) ((p : ℂ) - (q : ℂ) * Complex.I) (K : ℂ) e1 e2 e3
    (by push_cast at e4; linear_combination e4)
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have hsum : ((a : ℂ) + (b : ℂ) * Complex.I) + ((c : ℂ) + (d : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    apply hne
    apply cplx_eq_zero (a + c) (b + d)
    push_cast
    linear_combination h0
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hKc
    · exact absurd h' hsum
  · rcases mul_eq_zero.mp h with h' | h'
    · left
      apply cplx_eq_zero (p + a) (q + b)
      push_cast
      linear_combination h'
    · right
      apply cplx_eq_zero (p + c) (q + d)
      push_cast
      linear_combination h'

theorem walk_six {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : 6 ≤ l.length := by
  have he := walk_even hw
  obtain ⟨hne, hseg, hpw, hs1, hs2⟩ := hw
  rcases l with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, l'⟩⟩⟩⟩⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, List.length_nil] at he
    exact absurd he (by decide)
  · exfalso
    simp at hs1 hs2 hpw
    apply hpw
    left
    have e1 : v2.1 = -v1.1 := by linarith
    have e2 : v2.2 = -v1.2 := by linarith
    rw [e1, e2, abs_neg, abs_neg]
    exact ⟨rfl, rfl⟩
  · simp only [List.length_cons, List.length_nil] at he
    exact absurd he (by decide)
  · exfalso
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs1 hs2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hpw
    have s1 := (hseg v1 (by simp)).1
    have s2 := (hseg v2 (by simp)).1
    have s3 := (hseg v3 (by simp)).1
    have s4 := (hseg v4 (by simp)).1
    have hk : (k : ℤ) ^ 2 ≠ 0 := by
      intro h0
      have := (hseg v1 (by simp)).2.1
      have : v1.1 ^ 2 + v1.2 ^ 2 = 0 := by rw [s1, h0]
      have : v1.1 ^ 2 = 0 := by nlinarith [sq_nonneg v1.1, sq_nonneg v1.2]
      simp_all
    have h4 : (v1.1 + v2.1 + v3.1) ^ 2 + (v1.2 + v2.2 + v3.2) ^ 2 = (k : ℤ) ^ 2 := by
      have e1 : v4.1 = -(v1.1 + v2.1 + v3.1) := by linarith
      have e2 : v4.2 = -(v1.2 + v2.2 + v3.2) := by linarith
      rw [e1, e2] at s4
      linear_combination s4
    have hne' : ¬ (v1.1 + v2.1 = 0 ∧ v1.2 + v2.2 = 0) := by
      rintro ⟨e1, e2⟩
      apply n12
      left
      have f1 : v2.1 = -v1.1 := by linarith
      have f2 : v2.2 = -v1.2 := by linarith
      rw [f1, f2, abs_neg, abs_neg]
      exact ⟨rfl, rfl⟩
    rcases four_lemma v1.1 v1.2 v2.1 v2.2 v3.1 v3.2 _ hk s1 s2 s3 h4 hne' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · apply n13
      left
      have g1 : v3.1 = -v1.1 := by linarith
      have g2 : v3.2 = -v1.2 := by linarith
      rw [g1, g2, abs_neg, abs_neg]
      exact ⟨rfl, rfl⟩
    · apply n23
      left
      have g1 : v3.1 = -v2.1 := by linarith
      have g2 : v3.2 = -v2.2 := by linarith
      rw [g1, g2, abs_neg, abs_neg]
      exact ⟨rfl, rfl⟩
  · simp only [List.length_cons] at he ⊢
    rw [Nat.even_iff] at he
    omega

theorem not_dvd_coord {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k) {v : ℤ × ℤ} (h : IsSeg k v) :
    ¬ (p : ℤ) ∣ v.1 ∧ ¬ (p : ℤ) ∣ v.2 := by
  obtain ⟨hn, _, _, hg⟩ := h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hkZ : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
  have hk2 : (p : ℤ) ∣ (k : ℤ) ^ 2 := dvd_pow hkZ two_ne_zero
  have hgcd : ¬ ((p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2) := by
    rintro ⟨d1, d2⟩
    have := Int.dvd_gcd d1 d2
    rw [hg] at this
    exact hpZ.not_dvd_one (by exact_mod_cast this)
  constructor
  · intro d1
    apply hgcd
    refine ⟨d1, hpZ.dvd_of_dvd_pow (n := 2) ?_⟩
    have : v.2 ^ 2 = (k : ℤ) ^ 2 - v.1 ^ 2 := by linarith
    rw [this]
    exact dvd_sub hk2 (dvd_pow d1 two_ne_zero)
  · intro d2
    apply hgcd
    refine ⟨hpZ.dvd_of_dvd_pow (n := 2) ?_, d2⟩
    have : v.1 ^ 2 = (k : ℤ) ^ 2 - v.2 ^ 2 := by linarith
    rw [this]
    exact dvd_sub hk2 (dvd_pow d2 two_ne_zero)

/-- The `p`-part of `k ^ 2`, as an integer. -/
def Qp (k p : ℕ) : ℤ := (p : ℤ) ^ (2 * k.factorization p)

theorem Qp_dvd (k p : ℕ) : Qp k p ∣ (k : ℤ) ^ 2 := by
  unfold Qp
  have h : p ^ (2 * k.factorization p) ∣ k ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd k p) 2
  exact_mod_cast Int.natCast_dvd_natCast.mpr h

theorem Qp_coprime {k p : ℕ} (hp : p.Prime) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) : IsCoprime (Qp k p) x := by
  unfold Qp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hx)

theorem dichotomy {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k) {u w : ℤ × ℤ} (hu : IsSeg k u)
    (hw : IsSeg k w) :
    Qp k p ∣ u.1 * w.2 - u.2 * w.1 ∨ Qp k p ∣ u.1 * w.2 + u.2 * w.1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (u.1 * w.2 - u.2 * w.1) * (u.1 * w.2 + u.2 * w.1) = (k : ℤ) ^ 2 * (u.1 ^ 2 - w.1 ^ 2) := by
    linear_combination u.1 ^ 2 * hw.1 - w.1 ^ 2 * hu.1
  have hQ : Qp k p ∣ (u.1 * w.2 - u.2 * w.1) * (u.1 * w.2 + u.2 * w.1) := by
    rw [hprod]
    exact Dvd.dvd.mul_right (Qp_dvd k p) _
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have h2' : p ∣ 2 := by exact_mod_cast h2
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    have hk := (seg_parity hu).2
    subst hp2
    omega
  have hnot : ¬ ((p : ℤ) ∣ u.1 * w.2 - u.2 * w.1 ∧ (p : ℤ) ∣ u.1 * w.2 + u.2 * w.1) := by
    rintro ⟨d1, d2⟩
    have d3 : (p : ℤ) ∣ 2 * (u.1 * w.2) := by
      have := dvd_add d1 d2
      have e : u.1 * w.2 - u.2 * w.1 + (u.1 * w.2 + u.2 * w.1) = 2 * (u.1 * w.2) := by ring
      rwa [e] at this
    rcases hpZ.dvd_or_dvd d3 with h | h
    · exact hp2 h
    · rcases hpZ.dvd_or_dvd h with h' | h'
      · exact (not_dvd_coord hp hpk hu).1 h'
      · exact (not_dvd_coord hp hpk hw).2 h'
  by_cases hA : (p : ℤ) ∣ u.1 * w.2 - u.2 * w.1
  · have hB : ¬ (p : ℤ) ∣ u.1 * w.2 + u.2 * w.1 := fun hB => hnot ⟨hA, hB⟩
    left
    exact (Qp_coprime (k := k) hp hB).dvd_of_dvd_mul_right hQ
  · right
    exact (Qp_coprime (k := k) hp hA).dvd_of_dvd_mul_left hQ

theorem trans_lemma (Q x1 y1 xv yv xw yw : ℤ) (hQ : IsCoprime Q y1) :
    (Q ∣ x1 * yv - y1 * xv → Q ∣ x1 * yw - y1 * xw → Q ∣ xv * yw - yv * xw) ∧
    (Q ∣ x1 * yv + y1 * xv → Q ∣ x1 * yw + y1 * xw → Q ∣ xv * yw - yv * xw) ∧
    (Q ∣ x1 * yv - y1 * xv → Q ∣ x1 * yw + y1 * xw → Q ∣ xv * yw + yv * xw) ∧
    (Q ∣ x1 * yv + y1 * xv → Q ∣ x1 * yw - y1 * xw → Q ∣ xv * yw + yv * xw) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h3 := dvd_sub (Dvd.dvd.mul_left h2 yv) (Dvd.dvd.mul_left h1 yw)
    have e : yv * (x1 * yw - y1 * xw) - yw * (x1 * yv - y1 * xv) = y1 * (xv * yw - yv * xw) := by ring
    rw [e] at h3
    exact hQ.dvd_of_dvd_mul_left h3
  · have h3 := dvd_sub (Dvd.dvd.mul_left h1 yw) (Dvd.dvd.mul_left h2 yv)
    have e : yw * (x1 * yv + y1 * xv) - yv * (x1 * yw + y1 * xw) = y1 * (xv * yw - yv * xw) := by ring
    rw [e] at h3
    exact hQ.dvd_of_dvd_mul_left h3
  · have h3 := dvd_sub (Dvd.dvd.mul_left h2 yv) (Dvd.dvd.mul_left h1 yw)
    have e : yv * (x1 * yw + y1 * xw) - yw * (x1 * yv - y1 * xv) = y1 * (xv * yw + yv * xw) := by ring
    rw [e] at h3
    exact hQ.dvd_of_dvd_mul_left h3
  · have h3 := dvd_sub (Dvd.dvd.mul_left h1 yw) (Dvd.dvd.mul_left h2 yv)
    have e : yw * (x1 * yv + y1 * xv) - yv * (x1 * yw - y1 * xw) = y1 * (xv * yw + yv * xw) := by ring
    rw [e] at h3
    exact hQ.dvd_of_dvd_mul_left h3

theorem sq_dvd_of_forall {k : ℕ} (hk0 : k ≠ 0) (X : ℤ)
    (h : ∀ p ∈ k.primeFactors, Qp k p ∣ X) : (k : ℤ) ^ 2 ∣ X := by
  have e : (k : ℤ) ^ 2 = ((k ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hpj
  by_cases hj : j = 0
  · simp [hj]
  have hpk : p ∣ k := by
    have : p ∣ k ^ 2 := (dvd_pow_self p hj).trans hpj
    exact hp.dvd_of_dvd_pow this
  have hjle : j ≤ 2 * k.factorization p := by
    have := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hk0)).mp hpj
    simpa [Nat.factorization_pow] using this
  have hQ := h p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk0⟩)
  unfold Qp at hQ
  have hQ' : p ^ (2 * k.factorization p) ∣ X.natAbs := by
    rw [← Int.natCast_dvd]
    exact_mod_cast hQ
  exact (pow_dvd_pow p hjle).trans hQ'

theorem congr_of_pattern {k : ℕ} (hk0 : k ≠ 0) {u v w : ℤ × ℤ} (hsu : IsSeg k u)
    (hv : IsSeg k v) (hw : IsSeg k w)
    (hcases : (∀ p ∈ k.primeFactors,
        (Qp k p ∣ u.1 * v.2 - u.2 * v.1 ↔ Qp k p ∣ u.1 * w.2 - u.2 * w.1)) ∨
      (∀ p ∈ k.primeFactors,
        (Qp k p ∣ u.1 * v.2 - u.2 * v.1 ↔ ¬ Qp k p ∣ u.1 * w.2 - u.2 * w.1))) :
    Congr v w := by
  have hK : 0 < (k : ℤ) ^ 2 := by positivity
  have hcop : ∀ p ∈ k.primeFactors, IsCoprime (Qp k p) u.2 := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact Qp_coprime hp'.1 (not_dvd_coord hp'.1 hp'.2.1 hsu).2
  rcases hcases with hc | hc
  · have hd : (k : ℤ) ^ 2 ∣ v.1 * w.2 - v.2 * w.1 := by
      apply sq_dvd_of_forall hk0
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have T4 := trans_lemma (Qp k p) u.1 u.2 v.1 v.2 w.1 w.2 (hcop p hp)
      have Di := dichotomy hp'.1 hp'.2.1 hsu hv
      have Dj := dichotomy hp'.1 hp'.2.1 hsu hw
      have hcp := hc p hp
      by_cases hpi : Qp k p ∣ u.1 * v.2 - u.2 * v.1
      · exact T4.1 hpi (hcp.mp hpi)
      · have hpj : ¬ Qp k p ∣ u.1 * w.2 - u.2 * w.1 := fun h => hpi (hcp.mpr h)
        exact T4.2.1 (Di.resolve_left hpi) (Dj.resolve_left hpj)
    exact congr_of_dvd v.1 v.2 w.1 w.2 _ hK hv.1 hw.1 hd
  · have hd : (k : ℤ) ^ 2 ∣ v.1 * w.2 - v.2 * (-w.1) := by
      have e : v.1 * w.2 - v.2 * (-w.1) = v.1 * w.2 + v.2 * w.1 := by ring
      rw [e]
      apply sq_dvd_of_forall hk0
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have T4 := trans_lemma (Qp k p) u.1 u.2 v.1 v.2 w.1 w.2 (hcop p hp)
      have Di := dichotomy hp'.1 hp'.2.1 hsu hv
      have Dj := dichotomy hp'.1 hp'.2.1 hsu hw
      have hcp := hc p hp
      by_cases hpi : Qp k p ∣ u.1 * v.2 - u.2 * v.1
      · have hpj : ¬ Qp k p ∣ u.1 * w.2 - u.2 * w.1 := hcp.mp hpi
        exact T4.2.2.1 hpi (Dj.resolve_left hpj)
      · have hpj : Qp k p ∣ u.1 * w.2 - u.2 * w.1 := by
          by_contra hh
          exact hpi (hcp.mpr hh)
        exact T4.2.2.2 (Di.resolve_left hpi) hpj
    have h2 : (-w.1) ^ 2 + w.2 ^ 2 = (k : ℤ) ^ 2 := by
      linear_combination hw.1
    have := congr_of_dvd v.1 v.2 (-w.1) w.2 _ hK hv.1 h2 hd
    unfold Congr at this ⊢
    simpa [abs_neg] using this

end OMA.R8A386671

set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a386671 OMA.R8A386671 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main := by
  refine ⟨?_, fun k l hw => ⟨walk_even hw, walk_six hw⟩⟩
  rintro k ⟨l, hw⟩
  have hlen := walk_six hw
  obtain ⟨hne, hseg, hpw, _, _⟩ := hw
  have hu : l.head hne ∈ l := List.head_mem hne
  set u := l.head hne with hu_def
  have hsu := hseg u hu
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h1 := hsu.1
    have h2 := hsu.2.1
    have : u.1 ^ 2 = 0 := by push_cast at h1; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact h2 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hk1 : k ≠ 1 := by
    rintro rfl
    have h1 := hsu.1
    have ha : u.1 ^ 2 ≠ 0 := pow_ne_zero 2 hsu.2.1
    have hb : u.2 ^ 2 ≠ 0 := pow_ne_zero 2 hsu.2.2.1
    have ha' : 0 < u.1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
    have hb' : 0 < u.2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hb)
    push_cast at h1
    omega
  refine ⟨?_, ?_⟩
  · intro p hp hpk
    have hkodd := (seg_parity hsu).2
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have := Fact.mk hp
    have hb : ((u.2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (not_dvd_coord hp hpk hsu).2
    have hkz : ((k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
    have hsq : ((u.1 : ℤ) : ZMod p) ^ 2 = -((u.2 : ℤ) : ZMod p) ^ 2 := by
      have h1 := congrArg (fun z : ℤ => (z : ZMod p)) hsu.1
      push_cast at h1
      rw [hkz] at h1
      linear_combination h1
    have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb hsq
    have := hp.eq_two_or_odd
    omega
  · by_contra hω
    push_neg at hω
    obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < k)
    classical
    let pat : ℤ × ℤ → ℕ → Prop := fun w p => Qp k p ∣ u.1 * w.2 - u.2 * w.1
    let T := {p // p ∈ k.primeFactors.erase p0}
    let N : ℤ × ℤ → (T → Bool) := fun w t => decide (pat w t.1 ↔ pat w p0)
    let g : Fin l.length → (T → Bool) := fun i => N l[i]
    have hcardT : Fintype.card T = k.primeFactors.card - 1 := by
      simp [T, Finset.card_erase_of_mem hp0]
    have hcard : Fintype.card (T → Bool) < Fintype.card (Fin l.length) := by
      rw [Fintype.card_fun, Fintype.card_bool, hcardT, Fintype.card_fin]
      have : 2 ^ (k.primeFactors.card - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have hv := hseg l[i] (List.getElem_mem _)
    have hw := hseg l[j] (List.getElem_mem _)
    have hcases : (∀ p ∈ k.primeFactors, (pat l[i] p ↔ pat l[j] p)) ∨
        (∀ p ∈ k.primeFactors, (pat l[i] p ↔ ¬ pat l[j] p)) := by
      by_cases h0 : (pat l[i] p0 ↔ pat l[j] p0)
      · left
        intro p hp
        by_cases hpp : p = p0
        · rw [hpp]; exact h0
        · have ht := congrFun heq ⟨p, Finset.mem_erase.mpr ⟨hpp, hp⟩⟩
          simp only [g, N, decide_eq_decide] at ht
          tauto
      · right
        intro p hp
        by_cases hpp : p = p0
        · rw [hpp]; tauto
        · have ht := congrFun heq ⟨p, Finset.mem_erase.mpr ⟨hpp, hp⟩⟩
          simp only [g, N, decide_eq_decide] at ht
          tauto
    have hcong : Congr l[i] l[j] := congr_of_pattern hk0 hsu hv hw hcases
    have hpw' := List.pairwise_iff_getElem.mp hpw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hpw' i j i.2 j.2 h hcong
    · exact hpw' j i j.2 i.2 h (congr_symm hcong)
