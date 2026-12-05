import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Lemma 9(5) of Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035: the move `P_vw`.
For an all-odd primitive representation with `w ≡ 9 (mod 10)`, `v ≡ w (mod 8)` and
`w > 5v`, the state `(u, (v+3w)/4, (w-5v)/4)` is again a primitive representation of
`120n+23` and has smaller rank (it repairs the heptagonal coordinate and keeps the class
of `v` mod 6). This step is proved here.

What remains is the residual all-odd cone where no elementary move applies (the paper
settles it with its computer-certified finite cover, FIN-CELL, Theorem 15), split by the
class of the pentagonal coordinate: H1 for `v ≡ 1 (mod 6)`, H2 for `v ≡ 5 (mod 6)`. -/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- Same expression as the score of the parent reduction. -/
private def wt (u v w : ℕ) : ℕ :=
  let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
  let badV := if odd ∧ v % 6 = 1 then 0 else 1
  let badW := if odd ∧ w % 10 = 1 then 0 else 1
  let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
  let regretW := if (u + w) % 3 = 0 then 0 else badW
  let evenPenalty := if odd then 0 else 2
  5 * (badV + badW) + regretV + regretW + evenPenalty

private def rank (n u v w : ℕ) : ℕ := wt u v w * (3 * (120 * n + 23) + 1) + u + v + w

private lemma wt_odd {u v w : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 2 = 1) :
    wt u v w = 5 * ((if v % 6 = 1 then 0 else 1) + (if w % 10 = 1 then 0 else 1)) +
      (if u % 4 ≠ v % 4 then 0 else (if v % 6 = 1 then 0 else 1)) +
      (if (u + w) % 3 = 0 then 0 else (if w % 10 = 1 then 0 else 1)) := by
  simp [wt, hu, hv, hw]

private lemma rank_lt {n a b c u v w : ℕ} (hQ : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23)
    (h : wt a b c < wt u v w) : rank n a b c < rank n u v w := by
  have ha := Nat.le_self_pow two_ne_zero a
  have hb := Nat.le_self_pow two_ne_zero b
  have hc := Nat.le_self_pow two_ne_zero c
  have hs : a + b + c < 3 * (120 * n + 23) + 1 := by omega
  have := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1) (show wt a b c + 1 ≤ wt u v w from h)
  rw [Nat.add_mul, Nat.one_mul] at this
  unfold rank
  omega

private lemma lin {d a b c m : ℕ} (x y z : ℤ) (h : (m : ℤ) = x * a + y * b + z * c)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : d ∣ m := by
  rw [← Int.natCast_dvd_natCast, h]
  have ha' := Int.natCast_dvd_natCast.mpr ha
  have hb' := Int.natCast_dvd_natCast.mpr hb
  have hc' := Int.natCast_dvd_natCast.mpr hc
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha' x) (dvd_mul_of_dvd_right hb' y))
    (dvd_mul_of_dvd_right hc' z)

private lemma prim_of {u v w a b c k : ℕ} (hg : u.gcd (v.gcd w) = 1)
    (H : ∀ d, d ∣ a → d ∣ b → d ∣ c → d ∣ k * u ∧ d ∣ k * v ∧ d ∣ k * w)
    (hk : ∀ d, d ∣ a → d ∣ b → d ∣ c → d ∣ k → d = 1) : a.gcd (b.gcd c) = 1 := by
  have da := Nat.gcd_dvd_left a (b.gcd c)
  have dbc := Nat.gcd_dvd_right a (b.gcd c)
  have db := dbc.trans (Nat.gcd_dvd_left b c)
  have dc := dbc.trans (Nat.gcd_dvd_right b c)
  obtain ⟨h1, h2, h3⟩ := H _ da db dc
  have : a.gcd (b.gcd c) ∣ (k * u).gcd ((k * v).gcd (k * w)) :=
    Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hg, mul_one] at this
  exact hk _ da db dc this

private lemma gcd4 {c : ℕ} (h : c % 2 = 1) : Nat.gcd 4 c = 1 := by
  rcases (show c % 4 = 1 ∨ c % 4 = 3 by omega) with h' | h' <;> rw [Nat.gcd_rec, h'] <;> rfl

private lemma v_mod3 {n u v w : ℕ} (hQ : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23) :
    v % 3 ≠ 0 := by
  intro h
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have e : 15 * u ^ 2 + 5 * (3 * t) ^ 2 + 3 * w ^ 2 = 3 * (5 * u ^ 2 + 15 * t ^ 2 + w ^ 2) := by
    ring
  omega

/-- Lemma 9(5): `P_vw` on `(u, v, w)` gives `(u, (v+3w)/4, (w-5v)/4)`. -/
private lemma move5 {n u v w b c : ℕ} (hQ : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hg : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 2 = 1)
    (h9 : w % 10 = 9) (h8 : v % 8 = w % 8) (hb : 4 * b = v + 3 * w) (hc : 4 * c + 5 * v = w) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ rank n x y z < rank n u v w := by
  have hQ' : 15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
    have q : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 : ℚ) = 120 * n + 23 := by exact_mod_cast hQ
    have hb' : (4 * b : ℚ) = v + 3 * w := by exact_mod_cast hb
    have hc' : (4 * c + 5 * v : ℚ) = w := by exact_mod_cast hc
    have : (15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 : ℚ) = 120 * n + 23 := by
      linear_combination q + (5 / 16 * (4 * b + v + 3 * w)) * hb' +
        (3 / 16 * (4 * c + w - 5 * v)) * hc'
    exact_mod_cast this
  have h3 := v_mod3 hQ
  refine ⟨u, b, c, hQ', ?_, ?_⟩
  · refine prim_of (k := 4) hg (fun d da db dc => ⟨?_, ?_, ?_⟩)
      (fun d da _ _ dk => Nat.dvd_one.mp (gcd4 hu ▸ Nat.dvd_gcd dk da))
    · exact lin 4 0 0 (by push_cast; omega) da db dc
    · exact lin 0 1 (-3) (by push_cast; omega) da db dc
    · exact lin 0 5 1 (by push_cast; omega) da db dc
  · apply rank_lt hQ'
    have hb6 : b % 6 = v % 6 := by omega
    have hc10 : c % 10 = 1 := by omega
    have hw10 : ¬ w % 10 = 1 := by omega
    rw [wt_odd hu (by omega) (by omega), wt_odd hu hv hw, hb6, hc10]
    simp only [hw10, if_true, if_false]
    clear hQ hQ' hg
    split_ifs <;> omega

/-- The residual cone with `v ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (v.gcd w) = 1 → u % 2 = 1 → w % 2 = 1 → w % 10 = 9 → v % 6 = 1 →
    (u + w) % 3 ≠ 0 → (u % 3 = w % 3 → 2 * w ≤ 5 * u) → (v % 8 = w % 8 → w ≤ 5 * v) →
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ rank n x y z < rank n u v w

/-- The residual cone with `v ≡ 5 (mod 6)` (then also `u ≡ v (mod 4)` and `v ≤ 3u`). -/
def H2 : Prop :=
  ∀ n u v w : ℕ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (v.gcd w) = 1 → u % 2 = 1 → w % 2 = 1 → w % 10 = 9 → v % 6 = 5 →
    u % 4 = v % 4 → v ≤ 3 * u →
    (u + w) % 3 ≠ 0 → (u % 3 = w % 3 → 2 * w ≤ 5 * u) → (v % 8 = w % 8 → w ≤ 5 * v) →
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ rank n x y z < rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n u v w hQ hg ho h9 hm h3 h35
  obtain ⟨hu, hv, hw⟩ := ho
  by_cases h5 : v % 8 = w % 8 ∧ 5 * v < w
  · obtain ⟨b, hb⟩ : ∃ b, 4 * b = v + 3 * w := ⟨(v + 3 * w) / 4, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, 4 * c + 5 * v = w := ⟨(w - 5 * v) / 4, by omega⟩
    exact move5 hQ hg hu hv hw h9 h5.1 hb hc
  · have h5' : v % 8 = w % 8 → w ≤ 5 * v := fun h => by omega
    have hv3 := v_mod3 hQ
    rcases (show v % 6 = 1 ∨ v % 6 = 5 by omega) with hv6 | hv6
    · exact h1 n u v w hQ hg hu hw h9 hv6 h3 h35 h5'
    · exact h2 n u v w hQ hg hu hw h9 hv6 (by omega) (by omega) h3 h35 h5'

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
