import OMAStatements.S_arxiv_1805_04353

-- Problem: Extended Lagrange four-square theorem (arXiv:1805.04353), Conjecture 4.1 of
-- J. Lacalle and L. N. Gatti: every p-orthonormal system in Z^4 extends to a p-orthonormal base.
--
-- The argument follows F. Chamizo and J. Jimenez Urroz, Extendable orthogonal sets of integral
-- vectors (arXiv:2203.10635, Theorem 5.1), written out in integer coordinates.
-- * One vector v: the quaternion i v is orthogonal to v with the same norm.
-- * Three vectors: the generalized cross product t satisfies t_i^2 = p^2 (p - a_i^2 - b_i^2 - c_i^2),
--   so p divides t and t / p is the fourth vector.
-- * Two vectors v, w: L = w conj(v) is a pure quaternion of norm p^2 with L v = p w. Dividing by the
--   content g of L gives a primitive pure quaternion l of norm Q^2 (Q = p / g) with l v = Q w.
--   After a cyclic permutation of i, j, k and a sign change, l = a i + 2b j + 2c k with a odd.
--   Gaussian integer gcd gives alpha, delta with |alpha|^2 = (Q + a) / 2, |delta|^2 = (Q - a) / 2,
--   alpha delta = b + c i, so q = alpha + i delta j satisfies q i conj(q) = l and |q|^2 = Q.
--   Primitivity of l and oddness of Q show that Q divides conj(q) v, and with r = conj(q) v / Q the
--   vector q j r is integral, orthogonal to v = q r and w = q i r, and has norm p.
-- * Five pairwise orthogonal vectors of norm p cannot exist (the row Gram matrix is p I, hence so is
--   the column Gram matrix), so the extension by one vector at a time stops at a base.

namespace OMA.Proof_arxiv_1805_04353

lemma gauss_split (m n b c l1 l2 l3 : ℤ) (hm : 0 < m) (hmn : m * n = b ^ 2 + c ^ 2)
    (hl : l1 * (m - n) + l2 * (2 * b) + l3 * (2 * c) = 1) :
    ∃ a1 a2 d1 d2 : ℤ, a1 ^ 2 + a2 ^ 2 = m ∧ d1 ^ 2 + d2 ^ 2 = n ∧
      a1 * d1 - a2 * d2 = b ∧ a1 * d2 + a2 * d1 = c := by
  classical
  set M : GaussianInt := ⟨m, 0⟩ with hM
  set β : GaussianInt := ⟨b, c⟩ with hβ
  have hB := EuclideanDomain.gcd_eq_gcd_ab M β
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left M β
  obtain ⟨δ, hδ⟩ := EuclideanDomain.gcd_dvd_right M β
  set α := EuclideanDomain.gcd M β with hα
  set s := EuclideanDomain.gcdA M β
  set t := EuclideanDomain.gcdB M β
  have e1 := congrArg Zsqrtd.re hB
  have e2 := congrArg Zsqrtd.im hB
  have e3 := congrArg Zsqrtd.re hu
  have e4 := congrArg Zsqrtd.im hu
  have e5 := congrArg Zsqrtd.re hδ
  have e6 := congrArg Zsqrtd.im hδ
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, hM, hβ] at e1 e2 e3 e4 e5 e6
  generalize α.re = a1 at *
  generalize α.im = a2 at *
  generalize u.re = u1 at *
  generalize u.im = u2 at *
  generalize δ.re = d1 at *
  generalize δ.im = d2 at *
  generalize s.re = s1 at *
  generalize s.im = s2 at *
  generalize t.re = t1 at *
  generalize t.im = t2 at *
  -- m divides the norm of α
  have hdvd1 : m ∣ a1 ^ 2 + a2 ^ 2 := by
    refine ⟨m * (s1 ^ 2 + s2 ^ 2) + 2 * s1 * (b * t1 - c * t2) + 2 * s2 * (b * t2 + c * t1)
      + n * (t1 ^ 2 + t2 ^ 2), ?_⟩
    linear_combination (a1 + (m * s1 + (b * t1 - c * t2))) * e1
      + (a2 + (m * s2 + (b * t2 + c * t1))) * e2 + (-(t1 ^ 2 + t2 ^ 2)) * hmn
  clear hB hu hδ hα hM hβ
  clear s t α M β
  subst e3 e5 e6
  have hdvd2 : a1 ^ 2 + a2 ^ 2 ∣ a1 * u1 + -1 * a2 * u2 := by
    refine ⟨l1 * (u1 ^ 2 + u2 ^ 2) - l1 * (d1 ^ 2 + d2 ^ 2) + 2 * l2 * (u1 * d1 + u2 * d2)
      + 2 * l3 * (u1 * d2 - u2 * d1), ?_⟩
    linear_combination (-(a1 * u1 + -1 * a2 * u2)) * hl + (-l1) * hmn
      + (-(2*a1*d1*l3 - 2*a1*d2*l2 - a1*l1*u2 - 2*a2*d1*l2 - 2*a2*d2*l3 - a2*l1*u1)) * e4
  have hN : a1 ^ 2 + a2 ^ 2 = a1 * u1 + -1 * a2 * u2 :=
    Int.dvd_antisymm (by positivity) hm.le hdvd2 hdvd1
  refine ⟨a1, a2, d1, d2, hN, ?_, by ring, by ring⟩
  have hm0 : a1 * u1 + -1 * a2 * u2 ≠ 0 := hm.ne'
  apply mul_left_cancel₀ hm0
  rw [← hN] at hmn ⊢
  linear_combination -hmn

lemma core_final (a1 a2 d1 d2 t v0 v1 v2 v3 w0 w1 w2 w3 l1 l2 l3 : ℤ)
    (hQ : a1^2+a2^2+d1^2+d2^2 = 2*t+1)
    (hl : l1*(a1^2+a2^2-d1^2-d2^2) + l2*(2*(a1*d1-a2*d2)) + l3*(2*(a1*d2+a2*d1)) = 1)
    (h0 : -a1^2*v1 - 2*a1*d1*v2 - 2*a1*d2*v3 - a2^2*v1 - 2*a2*d1*v3 + 2*a2*d2*v2 + d1^2*v1 + d2^2*v1 = (a1^2+a2^2+d1^2+d2^2)*w0)
    (h1 : a1^2*v0 + 2*a1*d1*v3 - 2*a1*d2*v2 + a2^2*v0 - 2*a2*d1*v2 - 2*a2*d2*v3 - d1^2*v0 - d2^2*v0 = (a1^2+a2^2+d1^2+d2^2)*w1)
    (h2 : -a1^2*v3 + 2*a1*d1*v0 + 2*a1*d2*v1 - a2^2*v3 + 2*a2*d1*v1 - 2*a2*d2*v0 + d1^2*v3 + d2^2*v3 = (a1^2+a2^2+d1^2+d2^2)*w2)
    (h3 : a1^2*v2 - 2*a1*d1*v1 + 2*a1*d2*v0 + a2^2*v2 + 2*a2*d1*v0 + 2*a2*d2*v1 - d1^2*v2 - d2^2*v2 = (a1^2+a2^2+d1^2+d2^2)*w3)
    : ∃ x0 x1 x2 x3 : ℤ, x0*v0+x1*v1+x2*v2+x3*v3 = 0 ∧ x0*w0+x1*w1+x2*w2+x3*w3 = 0 ∧
      x0^2+x1^2+x2^2+x3^2 = v0^2+v1^2+v2^2+v3^2 := by
  have e0 : 2*(a1*v0 + a2*v1 + d1*v3 - d2*v2) = (a1^2+a2^2+d1^2+d2^2)*(a1*l1*v0 + a1*l1*w1 + a1*l2*v3 + a1*l2*w2 - a1*l3*v2 + a1*l3*w3 + a2*l1*v1 - a2*l1*w0 + a2*l2*v2 - a2*l2*w3 + a2*l3*v3 + a2*l3*w2 - d1*l1*v3 - d1*l1*w2 + d1*l2*v0 + d1*l2*w1 + d1*l3*v1 - d1*l3*w0 + d2*l1*v2 - d2*l1*w3 - d2*l2*v1 + d2*l2*w0 + d2*l3*v0 + d2*l3*w1) := by
    linear_combination (-2*(a1*v0 + a2*v1 + d1*v3 - d2*v2))*hl + (-a2*l1 - d1*l3 + d2*l2)*h0 + (a1*l1 + d1*l2 + d2*l3)*h1 + (a1*l2 + a2*l3 - d1*l1)*h2 + (a1*l3 - a2*l2 - d2*l1)*h3
  obtain ⟨z0, hz0⟩ : ∃ z : ℤ, a1*v0 + a2*v1 + d1*v3 - d2*v2 = (a1^2+a2^2+d1^2+d2^2)*z :=
    ⟨a1*v0 + a2*v1 + d1*v3 - d2*v2 - t*(a1*l1*v0 + a1*l1*w1 + a1*l2*v3 + a1*l2*w2 - a1*l3*v2 + a1*l3*w3 + a2*l1*v1 - a2*l1*w0 + a2*l2*v2 - a2*l2*w3 + a2*l3*v3 + a2*l3*w2 - d1*l1*v3 - d1*l1*w2 + d1*l2*v0 + d1*l2*w1 + d1*l3*v1 - d1*l3*w0 + d2*l1*v2 - d2*l1*w3 - d2*l2*v1 + d2*l2*w0 + d2*l3*v0 + d2*l3*w1), by linear_combination (-(a1*v0 + a2*v1 + d1*v3 - d2*v2))*hQ + (-t)*e0⟩
  have e1 : 2*(a1*v1 - a2*v0 + d1*v2 + d2*v3) = (a1^2+a2^2+d1^2+d2^2)*(a1*l1*v1 - a1*l1*w0 + a1*l2*v2 - a1*l2*w3 + a1*l3*v3 + a1*l3*w2 - a2*l1*v0 - a2*l1*w1 - a2*l2*v3 - a2*l2*w2 + a2*l3*v2 - a2*l3*w3 - d1*l1*v2 + d1*l1*w3 + d1*l2*v1 - d1*l2*w0 - d1*l3*v0 - d1*l3*w1 - d2*l1*v3 - d2*l1*w2 + d2*l2*v0 + d2*l2*w1 + d2*l3*v1 - d2*l3*w0) := by
    linear_combination (-2*(a1*v1 - a2*v0 + d1*v2 + d2*v3))*hl + (-a1*l1 - d1*l2 - d2*l3)*h0 + (-a2*l1 - d1*l3 + d2*l2)*h1 + (a1*l3 - a2*l2 - d2*l1)*h2 + (-a1*l2 - a2*l3 + d1*l1)*h3
  obtain ⟨z1, hz1⟩ : ∃ z : ℤ, a1*v1 - a2*v0 + d1*v2 + d2*v3 = (a1^2+a2^2+d1^2+d2^2)*z :=
    ⟨a1*v1 - a2*v0 + d1*v2 + d2*v3 - t*(a1*l1*v1 - a1*l1*w0 + a1*l2*v2 - a1*l2*w3 + a1*l3*v3 + a1*l3*w2 - a2*l1*v0 - a2*l1*w1 - a2*l2*v3 - a2*l2*w2 + a2*l3*v2 - a2*l3*w3 - d1*l1*v2 + d1*l1*w3 + d1*l2*v1 - d1*l2*w0 - d1*l3*v0 - d1*l3*w1 - d2*l1*v3 - d2*l1*w2 + d2*l2*v0 + d2*l2*w1 + d2*l3*v1 - d2*l3*w0), by linear_combination (-(a1*v1 - a2*v0 + d1*v2 + d2*v3))*hQ + (-t)*e1⟩
  have e2 : 2*(a1*v2 + a2*v3 - d1*v1 + d2*v0) = (a1^2+a2^2+d1^2+d2^2)*(a1*l1*v2 + a1*l1*w3 - a1*l2*v1 - a1*l2*w0 + a1*l3*v0 - a1*l3*w1 + a2*l1*v3 - a2*l1*w2 - a2*l2*v0 + a2*l2*w1 - a2*l3*v1 - a2*l3*w0 + d1*l1*v1 + d1*l1*w0 + d1*l2*v2 + d1*l2*w3 + d1*l3*v3 - d1*l3*w2 - d2*l1*v0 + d2*l1*w1 - d2*l2*v3 + d2*l2*w2 + d2*l3*v2 + d2*l3*w3) := by
    linear_combination (-2*(a1*v2 + a2*v3 - d1*v1 + d2*v0))*hl + (-a1*l2 - a2*l3 + d1*l1)*h0 + (-a1*l3 + a2*l2 + d2*l1)*h1 + (-a2*l1 - d1*l3 + d2*l2)*h2 + (a1*l1 + d1*l2 + d2*l3)*h3
  obtain ⟨z2, hz2⟩ : ∃ z : ℤ, a1*v2 + a2*v3 - d1*v1 + d2*v0 = (a1^2+a2^2+d1^2+d2^2)*z :=
    ⟨a1*v2 + a2*v3 - d1*v1 + d2*v0 - t*(a1*l1*v2 + a1*l1*w3 - a1*l2*v1 - a1*l2*w0 + a1*l3*v0 - a1*l3*w1 + a2*l1*v3 - a2*l1*w2 - a2*l2*v0 + a2*l2*w1 - a2*l3*v1 - a2*l3*w0 + d1*l1*v1 + d1*l1*w0 + d1*l2*v2 + d1*l2*w3 + d1*l3*v3 - d1*l3*w2 - d2*l1*v0 + d2*l1*w1 - d2*l2*v3 + d2*l2*w2 + d2*l3*v2 + d2*l3*w3), by linear_combination (-(a1*v2 + a2*v3 - d1*v1 + d2*v0))*hQ + (-t)*e2⟩
  have e3 : 2*(a1*v3 - a2*v2 - d1*v0 - d2*v1) = (a1^2+a2^2+d1^2+d2^2)*(a1*l1*v3 - a1*l1*w2 - a1*l2*v0 + a1*l2*w1 - a1*l3*v1 - a1*l3*w0 - a2*l1*v2 - a2*l1*w3 + a2*l2*v1 + a2*l2*w0 - a2*l3*v0 + a2*l3*w1 + d1*l1*v0 - d1*l1*w1 + d1*l2*v3 - d1*l2*w2 - d1*l3*v2 - d1*l3*w3 + d2*l1*v1 + d2*l1*w0 + d2*l2*v2 + d2*l2*w3 + d2*l3*v3 - d2*l3*w2) := by
    linear_combination (-2*(a1*v3 - a2*v2 - d1*v0 - d2*v1))*hl + (-a1*l3 + a2*l2 + d2*l1)*h0 + (a1*l2 + a2*l3 - d1*l1)*h1 + (-a1*l1 - d1*l2 - d2*l3)*h2 + (-a2*l1 - d1*l3 + d2*l2)*h3
  obtain ⟨z3, hz3⟩ : ∃ z : ℤ, a1*v3 - a2*v2 - d1*v0 - d2*v1 = (a1^2+a2^2+d1^2+d2^2)*z :=
    ⟨a1*v3 - a2*v2 - d1*v0 - d2*v1 - t*(a1*l1*v3 - a1*l1*w2 - a1*l2*v0 + a1*l2*w1 - a1*l3*v1 - a1*l3*w0 - a2*l1*v2 - a2*l1*w3 + a2*l2*v1 + a2*l2*w0 - a2*l3*v0 + a2*l3*w1 + d1*l1*v0 - d1*l1*w1 + d1*l2*v3 - d1*l2*w2 - d1*l3*v2 - d1*l3*w3 + d2*l1*v1 + d2*l1*w0 + d2*l2*v2 + d2*l2*w3 + d2*l3*v3 - d2*l3*w2), by linear_combination (-(a1*v3 - a2*v2 - d1*v0 - d2*v1))*hQ + (-t)*e3⟩
  have hQ0 : (a1^2+a2^2+d1^2+d2^2) ≠ 0 := by omega
  have hv0 : v0 = a1*z0 - a2*z1 - d1*z3 + d2*z2 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (a1)*hz0 + (-a2)*hz1 + (d2)*hz2 + (-d1)*hz3
  have hv1 : v1 = a1*z1 + a2*z0 - d1*z2 - d2*z3 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (a2)*hz0 + (a1)*hz1 + (-d1)*hz2 + (-d2)*hz3
  have hv2 : v2 = a1*z2 - a2*z3 + d1*z1 - d2*z0 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-d2)*hz0 + (d1)*hz1 + (a1)*hz2 + (-a2)*hz3
  have hv3 : v3 = a1*z3 + a2*z2 + d1*z0 + d2*z1 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (d1)*hz0 + (d2)*hz1 + (a2)*hz2 + (a1)*hz3
  have hw0 : w0 = -a1*z1 - a2*z0 - d1*z2 - d2*z3 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-1:ℤ)*h0 + (-a2)*hz0 + (-a1)*hz1 + (-d1)*hz2 + (-d2)*hz3
  have hw1 : w1 = a1*z0 - a2*z1 + d1*z3 - d2*z2 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-1:ℤ)*h1 + (a1)*hz0 + (-a2)*hz1 + (-d2)*hz2 + (d1)*hz3
  have hw2 : w2 = -a1*z3 - a2*z2 + d1*z0 + d2*z1 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-1:ℤ)*h2 + (d1)*hz0 + (d2)*hz1 + (-a2)*hz2 + (-a1)*hz3
  have hw3 : w3 = a1*z2 - a2*z3 - d1*z1 + d2*z0 := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-1:ℤ)*h3 + (d2)*hz0 + (-d1)*hz1 + (a1)*hz2 + (-a2)*hz3
  subst hv0 hv1 hv2 hv3 hw0 hw1 hw2 hw3
  exact ⟨-a1*z2 - a2*z3 + d1*z1 + d2*z0, a1*z3 - a2*z2 - d1*z0 + d2*z1, a1*z0 + a2*z1 + d1*z3 + d2*z2, -a1*z1 + a2*z0 - d1*z2 + d2*z3, by ring, by ring, by ring⟩

lemma sq_mod_four (x : ℤ) : (x % 2 = 1 → x ^ 2 % 4 = 1) ∧ (x % 2 = 0 → x ^ 2 % 4 = 0) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega

lemma core_mid (v0 v1 v2 v3 w0 w1 w2 w3 L1 L2 L3 Q l1 l2 l3 : ℤ) (hQ : 0 < Q)
    (hN : L1 ^ 2 + L2 ^ 2 + L3 ^ 2 = Q ^ 2) (hl : l1 * L1 + l2 * L2 + l3 * L3 = 1)
    (hodd : L1 % 2 = 1) (hpos : 0 < L1)
    (h0 : -L1*v1 - L2*v2 - L3*v3 = Q*w0) (h1 : L1*v0 + L2*v3 - L3*v2 = Q*w1)
    (h2 : -L1*v3 + L2*v0 + L3*v1 = Q*w2) (h3 : L1*v2 - L2*v1 + L3*v0 = Q*w3) :
    ∃ x0 x1 x2 x3 : ℤ, x0*v0+x1*v1+x2*v2+x3*v3 = 0 ∧ x0*w0+x1*w1+x2*w2+x3*w3 = 0 ∧
      x0^2+x1^2+x2^2+x3^2 = v0^2+v1^2+v2^2+v3^2 := by
  obtain ⟨s, rfl⟩ : ∃ s, L1 = 2 * s + 1 := ⟨L1 / 2, by omega⟩
  have hs : 0 ≤ s := by omega
  have hA := sq_mod_four L2
  have hB := sq_mod_four L3
  have hQodd : Q % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one Q with h | h
    · exfalso
      obtain ⟨t, rfl⟩ : ∃ t, Q = 2 * t := ⟨Q / 2, by omega⟩
      have e : L2 ^ 2 + L3 ^ 2 = 4 * (t ^ 2 - s ^ 2 - s) - 1 := by linear_combination hN
      rcases Int.emod_two_eq_zero_or_one L2 with h2' | h2' <;>
      rcases Int.emod_two_eq_zero_or_one L3 with h3' | h3'
      all_goals first
        | (have := hA.1 h2'; have := hB.1 h3'; omega)
        | (have := hA.1 h2'; have := hB.2 h3'; omega)
        | (have := hA.2 h2'; have := hB.1 h3'; omega)
        | (have := hA.2 h2'; have := hB.2 h3'; omega)
    · exact h
  obtain ⟨t, rfl⟩ : ∃ t, Q = 2 * t + 1 := ⟨Q / 2, by omega⟩
  have ht : s ≤ t := by nlinarith
  have e : L2 ^ 2 + L3 ^ 2 = 4 * (t ^ 2 + t - s ^ 2 - s) := by linear_combination hN
  have hL2 : L2 % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one L2 with h2' | h2' <;>
    rcases Int.emod_two_eq_zero_or_one L3 with h3' | h3'
    all_goals first
      | exact h2'
      | (have := hA.1 h2'; have := hB.1 h3'; omega)
      | (have := hA.1 h2'; have := hB.2 h3'; omega)
  have hL3 : L3 % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one L3 with h3' | h3'
    · exact h3'
    · have := hA.2 hL2; have := hB.1 h3'; omega
  obtain ⟨b, rfl⟩ : ∃ b, L2 = 2 * b := ⟨L2 / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, L3 = 2 * c := ⟨L3 / 2, by omega⟩
  have hmn : (t + s + 1) * (t - s) = b ^ 2 + c ^ 2 := by
    have : 4 * ((t + s + 1) * (t - s)) = 4 * (b ^ 2 + c ^ 2) := by linear_combination -e
    omega
  obtain ⟨a1, a2, d1, d2, hA', hD', hb, hc⟩ :=
    gauss_split (t + s + 1) (t - s) b c l1 l2 l3 (by omega) hmn (by linear_combination hl)
  subst hb hc
  exact core_final a1 a2 d1 d2 t v0 v1 v2 v3 w0 w1 w2 w3 l1 l2 l3
    (by linear_combination hA' + hD')
    (by linear_combination hl + l1 * hA' - l1 * hD')
    (by linear_combination h0 + (-v1) * hA' + v1 * hD' + (-w0) * hA' + (-w0) * hD')
    (by linear_combination h1 + (v0) * hA' + (-v0) * hD' + (-w1) * hA' + (-w1) * hD')
    (by linear_combination h2 + (-v3) * hA' + v3 * hD' + (-w2) * hA' + (-w2) * hD')
    (by linear_combination h3 + (v2) * hA' + (-v2) * hD' + (-w3) * hA' + (-w3) * hD')

lemma core_sign (v0 v1 v2 v3 w0 w1 w2 w3 L1 L2 L3 Q l1 l2 l3 : ℤ) (hQ : 0 < Q)
    (hN : L1 ^ 2 + L2 ^ 2 + L3 ^ 2 = Q ^ 2) (hl : l1 * L1 + l2 * L2 + l3 * L3 = 1)
    (hodd : L1 % 2 = 1)
    (h0 : -L1*v1 - L2*v2 - L3*v3 = Q*w0) (h1 : L1*v0 + L2*v3 - L3*v2 = Q*w1)
    (h2 : -L1*v3 + L2*v0 + L3*v1 = Q*w2) (h3 : L1*v2 - L2*v1 + L3*v0 = Q*w3) :
    ∃ x0 x1 x2 x3 : ℤ, x0*v0+x1*v1+x2*v2+x3*v3 = 0 ∧ x0*w0+x1*w1+x2*w2+x3*w3 = 0 ∧
      x0^2+x1^2+x2^2+x3^2 = v0^2+v1^2+v2^2+v3^2 := by
  rcases lt_or_gt_of_ne (show L1 ≠ 0 by omega) with hneg | hpos
  · obtain ⟨x0, x1, x2, x3, e1, e2, e3⟩ := core_mid v0 v1 v2 v3 (-w0) (-w1) (-w2) (-w3)
      (-L1) (-L2) (-L3) Q (-l1) (-l2) (-l3) hQ (by linear_combination hN) (by linear_combination hl)
      (by omega) (by omega) (by linear_combination -h0) (by linear_combination -h1)
      (by linear_combination -h2) (by linear_combination -h3)
    exact ⟨x0, x1, x2, x3, e1, by linear_combination -e2, e3⟩
  · exact core_mid v0 v1 v2 v3 w0 w1 w2 w3 L1 L2 L3 Q l1 l2 l3 hQ hN hl hodd hpos h0 h1 h2 h3

lemma core_any (v0 v1 v2 v3 w0 w1 w2 w3 L1 L2 L3 Q l1 l2 l3 : ℤ) (hQ : 0 < Q)
    (hN : L1 ^ 2 + L2 ^ 2 + L3 ^ 2 = Q ^ 2) (hl : l1 * L1 + l2 * L2 + l3 * L3 = 1)
    (h0 : -L1*v1 - L2*v2 - L3*v3 = Q*w0) (h1 : L1*v0 + L2*v3 - L3*v2 = Q*w1)
    (h2 : -L1*v3 + L2*v0 + L3*v1 = Q*w2) (h3 : L1*v2 - L2*v1 + L3*v0 = Q*w3) :
    ∃ x0 x1 x2 x3 : ℤ, x0*v0+x1*v1+x2*v2+x3*v3 = 0 ∧ x0*w0+x1*w1+x2*w2+x3*w3 = 0 ∧
      x0^2+x1^2+x2^2+x3^2 = v0^2+v1^2+v2^2+v3^2 := by
  have hsome : L1 % 2 = 1 ∨ L2 % 2 = 1 ∨ L3 % 2 = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨k1, rfl⟩ : ∃ k, L1 = 2 * k := ⟨L1 / 2, by omega⟩
    obtain ⟨k2, rfl⟩ : ∃ k, L2 = 2 * k := ⟨L2 / 2, by omega⟩
    obtain ⟨k3, rfl⟩ : ∃ k, L3 = 2 * k := ⟨L3 / 2, by omega⟩
    have : (2:ℤ) * (l1 * k1 + l2 * k2 + l3 * k3) = 1 := by linear_combination hl
    omega
  rcases hsome with h | h | h
  · exact core_sign v0 v1 v2 v3 w0 w1 w2 w3 L1 L2 L3 Q l1 l2 l3 hQ hN hl h h0 h1 h2 h3
  · obtain ⟨x0, x1, x2, x3, e1, e2, e3⟩ := core_sign v0 v2 v3 v1 w0 w2 w3 w1
      L2 L3 L1 Q l2 l3 l1 hQ (by linear_combination hN) (by linear_combination hl) h
      (by linear_combination h0) (by linear_combination h2) (by linear_combination h3)
      (by linear_combination h1)
    exact ⟨x0, x3, x1, x2, by linear_combination e1, by linear_combination e2,
      by linear_combination e3⟩
  · obtain ⟨x0, x1, x2, x3, e1, e2, e3⟩ := core_sign v0 v3 v1 v2 w0 w3 w1 w2
      L3 L1 L2 Q l3 l1 l2 hQ (by linear_combination hN) (by linear_combination hl) h
      (by linear_combination h0) (by linear_combination h3) (by linear_combination h1)
      (by linear_combination h2)
    exact ⟨x0, x2, x3, x1, by linear_combination e1, by linear_combination e2,
      by linear_combination e3⟩

/-- Two orthogonal vectors of norm `p` in `ℤ⁴` admit a third one orthogonal to both. -/
lemma ext_two (p v0 v1 v2 v3 w0 w1 w2 w3 : ℤ) (hp : 0 < p)
    (hv : v0^2+v1^2+v2^2+v3^2 = p) (hw : w0^2+w1^2+w2^2+w3^2 = p)
    (hvw : v0*w0+v1*w1+v2*w2+v3*w3 = 0) :
    ∃ x0 x1 x2 x3 : ℤ, x0*v0+x1*v1+x2*v2+x3*v3 = 0 ∧ x0*w0+x1*w1+x2*w2+x3*w3 = 0 ∧
      x0^2+x1^2+x2^2+x3^2 = p := by
  set L1 := -w0*v1 + w1*v0 - w2*v3 + w3*v2 with hL1
  set L2 := -w0*v2 + w1*v3 + w2*v0 - w3*v1 with hL2
  set L3 := -w0*v3 - w1*v2 + w2*v1 + w3*v0 with hL3
  have k0 : -L1*v1 - L2*v2 - L3*v3 = p*w0 := by linear_combination w0 * hv - v0 * hvw
  have k1 : L1*v0 + L2*v3 - L3*v2 = p*w1 := by linear_combination w1 * hv - v1 * hvw
  have k2 : -L1*v3 + L2*v0 + L3*v1 = p*w2 := by linear_combination w2 * hv - v2 * hvw
  have k3 : L1*v2 - L2*v1 + L3*v0 = p*w3 := by linear_combination w3 * hv - v3 * hvw
  have kN : L1^2 + L2^2 + L3^2 = p^2 := by
    linear_combination (w0^2+w1^2+w2^2+w3^2) * hv + p * hw - (v0*w0+v1*w1+v2*w2+v3*w3) * hvw
  clear_value L1 L2 L3
  set g12 : ℤ := (Int.gcd L1 L2 : ℤ) with hg12
  set g : ℤ := (Int.gcd g12 L3 : ℤ) with hg
  have hB12 := Int.gcd_eq_gcd_ab L1 L2
  have hB := Int.gcd_eq_gcd_ab g12 L3
  rw [← hg12] at hB12
  rw [← hg] at hB
  obtain ⟨m1, hm1⟩ := (Int.gcd_dvd_left g12 L3).trans (Int.gcd_dvd_left L1 L2)
  obtain ⟨m2, hm2⟩ := (Int.gcd_dvd_left g12 L3).trans (Int.gcd_dvd_right L1 L2)
  obtain ⟨m3, hm3⟩ := Int.gcd_dvd_right g12 L3
  rw [← hg] at hm1 hm2 hm3
  have hg0 : 0 ≤ g := by positivity
  have hpp : g ^ 2 ∣ p ^ 2 := ⟨m1^2 + m2^2 + m3^2, by rw [← kN, hm1, hm2, hm3]; ring⟩
  obtain ⟨Q, hQ⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hpp
  have hgpos : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hQ; omega
  have hgne : g ≠ 0 := hgpos.ne'
  have hQpos : 0 < Q := by
    rcases lt_trichotomy Q 0 with h | h | h
    · nlinarith
    · rw [h] at hQ; omega
    · exact h
  obtain ⟨x0, x1, x2, x3, e1, e2, e3⟩ := core_any v0 v1 v2 v3 w0 w1 w2 w3 m1 m2 m3 Q
    (g12.gcdA L3 * L1.gcdA L2) (g12.gcdA L3 * L1.gcdB L2) (g12.gcdB L3) hQpos
    (by
      apply mul_left_cancel₀ (pow_ne_zero 2 hgne)
      linear_combination kN + (-(g*m1 + L1)) * hm1 + (-(g*m2 + L2)) * hm2
        + (-(g*m3 + L3)) * hm3 + (g*Q + p) * hQ)
    (by
      apply mul_left_cancel₀ hgne
      linear_combination -hB - (g12.gcdA L3) * hB12 - (g12.gcdA L3 * L1.gcdA L2) * hm1
        - (g12.gcdA L3 * L1.gcdB L2) * hm2 - (g12.gcdB L3) * hm3)
    (by apply mul_left_cancel₀ hgne; linear_combination k0 + v1 * hm1 + v2 * hm2 + v3 * hm3 + w0 * hQ)
    (by apply mul_left_cancel₀ hgne; linear_combination k1 - v0 * hm1 - v3 * hm2 + v2 * hm3 + w1 * hQ)
    (by apply mul_left_cancel₀ hgne; linear_combination k2 + v3 * hm1 - v0 * hm2 - v1 * hm3 + w2 * hQ)
    (by apply mul_left_cancel₀ hgne; linear_combination k3 - v2 * hm1 + v1 * hm2 - v0 * hm3 + w3 * hQ)
  exact ⟨x0, x1, x2, x3, e1, e2, by rw [e3, hv]⟩


lemma cross_sq (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 p : ℤ)
    (hx : x1^2+x2^2+x3^2+x4^2 = p) (hy : y1^2+y2^2+y3^2+y4^2 = p) (hz : z1^2+z2^2+z3^2+z4^2 = p)
    (hxy : x1*y1+x2*y2+x3*y3+x4*y4 = 0) (hxz : x1*z1+x2*z2+x3*z3+x4*z4 = 0)
    (hyz : y1*z1+y2*z2+y3*z3+y4*z4 = 0) :
    (x1*(y2*z3-y3*z2) - x2*(y1*z3-y3*z1) + x3*(y1*z2-y2*z1))^2 = p^2*(p-x4^2-y4^2-z4^2) := by
  linear_combination (p^2 - p*y4^2 - p*z4^2) * hx + (p*x1^2 + p*x2^2 + p*x3^2 - x1^2*z4^2 - x2^2*z4^2 - x3^2*z4^2 - x4^2*z4^2) * hy + (x1^2*y1^2 + x1^2*y2^2 + x1^2*y3^2 + x2^2*y1^2 + x2^2*y2^2 + x2^2*y3^2 + x3^2*y1^2 + x3^2*y2^2 + x3^2*y3^2 - x4^2*y4^2) * hz + (-x1*y1*z1^2 - x1*y1*z2^2 - x1*y1*z3^2 - x2*y2*z1^2 - x2*y2*z2^2 - x2*y2*z3^2 - x3*y3*z1^2 - x3*y3*z2^2 - x3*y3*z3^2 + x4*y4*z1^2 + x4*y4*z2^2 + x4*y4*z3^2 + 2*x4*y4*z4^2) * hxy + (-x1*y1^2*z1 - 2*x1*y1*y4*z4 - x1*y2^2*z1 - x1*y3^2*z1 - x2*y1^2*z2 - x2*y2^2*z2 - 2*x2*y2*y4*z4 - x2*y3^2*z2 - x3*y1^2*z3 - x3*y2^2*z3 - x3*y3^2*z3 - 2*x3*y3*y4*z4 + x4*y1^2*z4 + x4*y2^2*z4 + x4*y3^2*z4) * hxz + (x1^2*y1*z1 - x1^2*y2*z2 - x1^2*y3*z3 + x1^2*y4*z4 + 2*x1*x2*y1*z2 + 2*x1*x2*y2*z1 + 2*x1*x3*y1*z3 + 2*x1*x3*y3*z1 - x2^2*y1*z1 + x2^2*y2*z2 - x2^2*y3*z3 + x2^2*y4*z4 + 2*x2*x3*y2*z3 + 2*x2*x3*y3*z2 - x3^2*y1*z1 - x3^2*y2*z2 + x3^2*y3*z3 + x3^2*y4*z4) * hyz

lemma p_dvd_of_sq (t p K : ℤ) (h : t ^ 2 = p ^ 2 * K) : p ∣ t :=
  (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨K, h⟩

/-- Three pairwise orthogonal vectors of norm `p` in `ℤ⁴` admit a fourth one. -/
lemma ext_three (p a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℤ) (hp : 0 < p)
    (ha : a0^2+a1^2+a2^2+a3^2 = p) (hb : b0^2+b1^2+b2^2+b3^2 = p) (hc : c0^2+c1^2+c2^2+c3^2 = p)
    (hab : a0*b0+a1*b1+a2*b2+a3*b3 = 0) (hac : a0*c0+a1*c1+a2*c2+a3*c3 = 0)
    (hbc : b0*c0+b1*c1+b2*c2+b3*c3 = 0) :
    ∃ x0 x1 x2 x3 : ℤ, x0*a0+x1*a1+x2*a2+x3*a3 = 0 ∧ x0*b0+x1*b1+x2*b2+x3*b3 = 0 ∧
      x0*c0+x1*c1+x2*c2+x3*c3 = 0 ∧ x0^2+x1^2+x2^2+x3^2 = p := by
  have s3 := cross_sq a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 p ha hb hc hab hac hbc
  have s2 := cross_sq a0 a1 a3 a2 b0 b1 b3 b2 c0 c1 c3 c2 p (by linear_combination ha)
    (by linear_combination hb) (by linear_combination hc) (by linear_combination hab)
    (by linear_combination hac) (by linear_combination hbc)
  have s1 := cross_sq a0 a2 a3 a1 b0 b2 b3 b1 c0 c2 c3 c1 p (by linear_combination ha)
    (by linear_combination hb) (by linear_combination hc) (by linear_combination hab)
    (by linear_combination hac) (by linear_combination hbc)
  have s0 := cross_sq a1 a2 a3 a0 b1 b2 b3 b0 c1 c2 c3 c0 p (by linear_combination ha)
    (by linear_combination hb) (by linear_combination hc) (by linear_combination hab)
    (by linear_combination hac) (by linear_combination hbc)
  obtain ⟨d0, hd0⟩ := p_dvd_of_sq (-(a1*(b2*c3-b3*c2) - a2*(b1*c3-b3*c1) + a3*(b1*c2-b2*c1))) p
    (p-a0^2-b0^2-c0^2) (by rw [neg_sq]; exact s0)
  obtain ⟨d1, hd1⟩ := p_dvd_of_sq _ _ _ s1
  obtain ⟨d2, hd2⟩ := p_dvd_of_sq (-(a0*(b1*c3-b3*c1) - a1*(b0*c3-b3*c0) + a3*(b0*c1-b1*c0))) p
    (p-a2^2-b2^2-c2^2) (by rw [neg_sq]; exact s2)
  obtain ⟨d3, hd3⟩ := p_dvd_of_sq _ _ _ s3
  have hp0 : p ≠ 0 := hp.ne'
  refine ⟨d0, d1, d2, d3, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination (-a0) * hd0 + (-a1) * hd1 + (-a2) * hd2 + (-a3) * hd3
  · apply mul_left_cancel₀ hp0
    linear_combination (-b0) * hd0 + (-b1) * hd1 + (-b2) * hd2 + (-b3) * hd3
  · apply mul_left_cancel₀ hp0
    linear_combination (-c0) * hd0 + (-c1) * hd1 + (-c2) * hd2 + (-c3) * hd3
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination s0 + s1 + s2 + s3
      - (-(a1*(b2*c3-b3*c2) - a2*(b1*c3-b3*c1) + a3*(b1*c2-b2*c1)) + p*d0) * hd0
      - ((a0*(b2*c3-b3*c2) - a2*(b0*c3-b3*c0) + a3*(b0*c2-b2*c0)) + p*d1) * hd1
      - (-(a0*(b1*c3-b3*c1) - a1*(b0*c3-b3*c0) + a3*(b0*c1-b1*c0)) + p*d2) * hd2
      - ((a0*(b1*c2-b2*c1) - a1*(b0*c2-b2*c0) + a2*(b0*c1-b1*c0)) + p*d3) * hd3
      - p^2 * ha - p^2 * hb - p^2 * hc


open OMA.S_arxiv_1805_04353 in
lemma no_fifth (p : ℤ) (hp : 0 < p) (a b c d e : Fin 4 → ℤ)
    (ha : normSq a = p) (hb : normSq b = p) (hc : normSq c = p) (hd : normSq d = p)
    (he : normSq e = p)
    (hab : dot a b = 0) (hac : dot a c = 0) (had : dot a d = 0) (hbc : dot b c = 0)
    (hbd : dot b d = 0) (hcd : dot c d = 0)
    (hae : dot a e = 0) (hbe : dot b e = 0) (hce : dot c e = 0) (hde : dot d e = 0) : False := by
  simp only [normSq, dot, Fin.sum_univ_four] at *
  set rows : Fin 4 → Fin 4 → ℤ := ![a, b, c, d] with hrows
  set M : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => (rows i j : ℚ) with hM
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hMM : ((p : ℚ)⁻¹ • M) * M.transpose = 1 := by
    ext i k
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hM, Matrix.of_apply, Fin.sum_univ_four, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases k <;>
      simp [hrows] <;> field_simp <;> norm_cast <;> linarith
  have hcomm : M.transpose * ((p : ℚ)⁻¹ • M) = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hMM
  set E : Fin 4 → ℚ := fun j => (e j : ℚ) with hE
  have hME : M.mulVec E = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Fin.sum_univ_four, hE,
      Pi.zero_apply]
    fin_cases i <;> simp [hrows] <;> norm_cast
  have hE0 : E = 0 := by
    rw [← Matrix.one_mulVec E, ← hcomm, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hME,
      smul_zero, Matrix.mulVec_zero]
  have h0 : e 0 = 0 := by simpa [hE] using congrFun hE0 0
  have h1 : e 1 = 0 := by simpa [hE] using congrFun hE0 1
  have h2 : e 2 = 0 := by simpa [hE] using congrFun hE0 2
  have h3 : e 3 = 0 := by simpa [hE] using congrFun hE0 3
  rw [h0, h1, h2, h3] at he
  omega

open OMA.S_arxiv_1805_04353 in
lemma dot_comm' (v w : Fin 4 → ℤ) : dot v w = dot w v := by
  simp only [dot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open OMA.S_arxiv_1805_04353 in
lemma dot_self' (v : Fin 4 → ℤ) : dot v v = normSq v := by
  simp only [dot, normSq]; exact Finset.sum_congr rfl fun i _ => (sq _).symm

open OMA.S_arxiv_1805_04353 in
lemma card_le_four (p : ℤ) (hp : 0 < p) (S : Finset (Fin 4 → ℤ)) (hS : IsPOrthonormal p S) :
    S.card ≤ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  obtain ⟨a, T1, haT, rfl, hT1⟩ := Finset.card_eq_succ.mp hT
  obtain ⟨b, T2, hbT, rfl, hT2⟩ := Finset.card_eq_succ.mp hT1
  obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.mp hT2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haT hbT
  have mem : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 4 → ℤ)), x ∈ S := fun x hx => by
    apply hTS; simpa using hx
  have N : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 4 → ℤ)), normSq x = p := fun x hx =>
    hS.1 x (mem x hx)
  have D : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 4 → ℤ)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 4 → ℤ)),
      x ≠ y → dot x y = 0 := fun x hx y hy hxy => hS.2 x (mem x hx) y (mem y hy) hxy
  exact no_fifth p hp a b c d e (N a (by simp)) (N b (by simp)) (N c (by simp)) (N d (by simp))
    (N e (by simp)) (D a (by simp) b (by simp) haT.1) (D a (by simp) c (by simp) haT.2.1)
    (D a (by simp) d (by simp) haT.2.2.1) (D b (by simp) c (by simp) hbT.1)
    (D b (by simp) d (by simp) hbT.2.1) (D c (by simp) d (by simp) hcd)
    (D a (by simp) e (by simp) haT.2.2.2) (D b (by simp) e (by simp) hbT.2.2)
    (D c (by simp) e (by simp) hce) (D d (by simp) e (by simp) hde)

open OMA.S_arxiv_1805_04353 in
lemma exists_perp (p : ℤ) (hp : 0 < p) (S : Finset (Fin 4 → ℤ)) (hS : IsPOrthonormal p S)
    (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    ∃ y : Fin 4 → ℤ, (∀ v ∈ S, dot v y = 0) ∧ normSq y = p := by
  have hN := hS.1
  have hD := hS.2
  interval_cases hcard : S.card
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha := hN a (by simp)
    refine ⟨![-a 1, a 0, -a 3, a 2], ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      simp [dot, Fin.sum_univ_four]; ring
    · simp only [normSq, Fin.sum_univ_four] at ha ⊢
      simp; linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hN a (by simp)
    have hb := hN b (by simp)
    have hab' := hD a (by simp) b (by simp) hab
    simp only [normSq, dot, Fin.sum_univ_four] at ha hb hab'
    obtain ⟨x0, x1, x2, x3, e1, e2, e3⟩ :=
      ext_two p (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) hp ha hb hab'
    refine ⟨![x0, x1, x2, x3], ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [dot, Fin.sum_univ_four] <;> linarith
    · simp [normSq, Fin.sum_univ_four]; linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha := hN a (by simp)
    have hb := hN b (by simp)
    have hc := hN c (by simp)
    have hab' := hD a (by simp) b (by simp) hab
    have hac' := hD a (by simp) c (by simp) hac
    have hbc' := hD b (by simp) c (by simp) hbc
    simp only [normSq, dot, Fin.sum_univ_four] at ha hb hc hab' hac' hbc'
    obtain ⟨x0, x1, x2, x3, e1, e2, e3, e4⟩ :=
      ext_three p (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) hp
        ha hb hc hab' hac' hbc'
    refine ⟨![x0, x1, x2, x3], ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [dot, Fin.sum_univ_four] <;> linarith
    · simp [normSq, Fin.sum_univ_four]; linarith

end OMA.Proof_arxiv_1805_04353

open OMA.Proof_arxiv_1805_04353 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04353.main := by
  intro p hp S hne hS
  have hp0 : 0 < p := by omega
  suffices H : ∀ n : ℕ, ∀ S : Finset (Fin 4 → ℤ), S.card + n = 4 → 1 ≤ S.card →
      OMA.S_arxiv_1805_04353.IsPOrthonormal p S →
      ∃ B : Finset (Fin 4 → ℤ), S ⊆ B ∧ B.card = 4 ∧ OMA.S_arxiv_1805_04353.IsPOrthonormal p B by
    have h4 := card_le_four p hp0 S hS
    exact H (4 - S.card) S (by omega) (Finset.card_pos.mpr hne) hS
  intro n
  induction n with
  | zero => intro S hc _ hS; exact ⟨S, subset_rfl, by omega, hS⟩
  | succ n ih =>
    intro S hc h1 hS
    obtain ⟨y, hy, hyn⟩ := exists_perp p hp0 S hS h1 (by omega)
    have hyS : y ∉ S := fun hmem => by
      have h := hy y hmem
      rw [dot_self'] at h
      omega
    have hS' : OMA.S_arxiv_1805_04353.IsPOrthonormal p (insert y S) := by
      refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hyn
        · exact hS.1 v hv
      · rcases Finset.mem_insert.mp hv with hv1 | hv1 <;>
          rcases Finset.mem_insert.mp hw with hw1 | hw1
        · exact absurd (hv1.trans hw1.symm) hvw
        · rw [hv1, dot_comm']; exact hy w hw1
        · rw [hw1]; exact hy v hv1
        · exact hS.2 v hv1 w hw1 hvw
    obtain ⟨B, hB1, hB2, hB3⟩ := ih (insert y S)
      (by rw [Finset.card_insert_of_notMem hyS]; omega) (by simp) hS'
    exact ⟨B, (Finset.subset_insert y S).trans hB1, hB2, hB3⟩
