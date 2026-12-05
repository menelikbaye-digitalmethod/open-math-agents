import OMAReductions.R_OeisA281976_conjecture_R1
import Mathlib

/-!
# Primitive offsets in the four-square problem

Normalize the two square roots by their gcd and extract the minimal common scale
needed for their square difference to be divisible by 24. The remaining sum of
two squares is detected by the parity of its prime valuations.
-/

namespace Sun281

private theorem square_mod_eight (n : ℕ) :
    n ^ 2 % 8 = if n % 2 = 1 then 1 else if n % 4 = 0 then 0 else 4 := by
  rw [Nat.pow_mod n 2 8, ← Nat.mod_mod_of_dvd n (show 2 ∣ 8 by decide),
    ← Nat.mod_mod_of_dvd n (show 4 ∣ 8 by decide)]
  have hn := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide

private theorem square_mod_three (n : ℕ) :
    n ^ 2 % 3 = if n % 3 = 0 then 0 else 1 := by
  rw [Nat.pow_mod n 2 3]
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases n % 3 <;> decide

private theorem square_mul_mod (a b n : ℕ) :
    (a * b) ^ 2 % n = (a ^ 2 % n * (b ^ 2 % n)) % n := by
  rw [mul_pow]
  exact Nat.mul_mod (a ^ 2) (b ^ 2) n

private theorem gap_mod {a b y n : ℕ} (hd : n ∣ 24)
    (heq : b = a + 24 * y) : a ≡ b [MOD n] := by
  have hy : n ∣ 24 * y := hd.trans (dvd_mul_right 24 y)
  change a % n = b % n
  rw [heq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hy, add_zero, Nat.mod_mod]

private theorem coprime_excludes {d r s : ℕ} (hc : r.Coprime s) (hd : 1 < d)
    (hr : r % d = 0) (hs : s % d = 0) : False := by
  have hg := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hr)
    (Nat.dvd_iff_mod_eq_zero.mpr hs)
  change Nat.gcd r s = 1 at hc
  rw [hc] at hg
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hd) hg

private theorem square_mul_mod_three {g r s : ℕ} :
    (g * r) ^ 2 ≡ (g * s) ^ 2 [MOD 3] ↔
      g % 3 = 0 ∨ (r % 3 = 0 ↔ s % 3 = 0) := by
  change (g * r) ^ 2 % 3 = (g * s) ^ 2 % 3 ↔ _
  rw [square_mul_mod g r 3, square_mul_mod g s 3, square_mod_three g,
    square_mod_three r, square_mod_three s]
  split <;> split <;> split <;> simp_all

/-- Every common scale giving a gap divisible by 24 is a multiple of the least scale. -/
theorem scale_dvd {g r s y : ℕ} (hc : r.Coprime s)
    (heq : (g * s) ^ 2 = (g * r) ^ 2 + 24 * y) :
    ((if r % 2 = s % 2 then 1 else 4) *
      (if r % 3 ≠ 0 ∧ s % 3 ≠ 0 then 1 else 3)) ∣ g := by
  have h4 : (if r % 2 = s % 2 then 1 else 4) ∣ g := by
    split_ifs with hrs
    · exact one_dvd g
    have h := gap_mod (by decide : 8 ∣ 24) heq
    change (g * r) ^ 2 % 8 = (g * s) ^ 2 % 8 at h
    rw [square_mul_mod g r 8, square_mul_mod g s 8, square_mod_eight g,
      square_mod_eight r, square_mod_eight s] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    repeat' split at h
    all_goals omega
  have h3 : (if r % 3 ≠ 0 ∧ s % 3 ≠ 0 then 1 else 3) ∣ g := by
    split_ifs with hrs
    · exact one_dvd g
    have h := square_mul_mod_three.mp (gap_mod (by decide : 3 ∣ 24) heq)
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases h with hg | h
    · exact hg
    by_cases hr : r % 3 = 0
    · exact (coprime_excludes hc (by decide) hr (h.mp hr)).elim
    · exact (hrs ⟨hr, fun hs => hr (h.mpr hs)⟩).elim
  have hm : Nat.Coprime (if r % 2 = s % 2 then 1 else 4)
      (if r % 3 ≠ 0 ∧ s % 3 ≠ 0 then 1 else 3) := by
    split_ifs <;> decide
  exact hm.mul_dvd_of_dvd_of_dvd h4 h3

/-- The least scale gives a gap divisible by 24. -/
theorem root_gap {r s : ℕ} (hc : r.Coprime s) (hrs : r ≤ s) :
    let m : ℕ := (if r % 2 = s % 2 then 1 else 4) *
      (if r % 3 ≠ 0 ∧ s % 3 ≠ 0 then 1 else 3)
    24 ∣ ((m * s) ^ 2 - (m * r) ^ 2) := by
  intro m
  have h8 : (m * r) ^ 2 ≡ (m * s) ^ 2 [MOD 8] := by
    change (m * r) ^ 2 % 8 = (m * s) ^ 2 % 8
    rw [square_mul_mod m r 8, square_mul_mod m s 8, square_mod_eight r, square_mod_eight s]
    by_cases hp : r % 2 = s % 2
    · have hr : r % 2 = 1 := by
        by_contra hn
        have hzero : r % 2 = 0 := by omega
        exact coprime_excludes hc (by decide) hzero (by omega)
      have hs : s % 2 = 1 := hp.symm.trans hr
      simp [hr, hs]
    · have hm4 : m % 4 = 0 := by
        dsimp [m]
        rw [if_neg hp]
        omega
      have hm2 : m % 2 ≠ 1 := by omega
      simp [square_mod_eight m, hm2, hm4]
  have h3 : (m * r) ^ 2 ≡ (m * s) ^ 2 [MOD 3] := by
    apply square_mul_mod_three.mpr
    by_cases hp : r % 3 ≠ 0 ∧ s % 3 ≠ 0
    · exact Or.inr ⟨fun hr => (hp.1 hr).elim, fun hs => (hp.2 hs).elim⟩
    · apply Or.inl
      dsimp [m]
      rw [if_neg hp]
      omega
  have hle : (m * r) ^ 2 ≤ (m * s) ^ 2 := by gcongr
  have h := (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hle).mp h8) ((Nat.modEq_iff_dvd' hle).mp h3)
  exact h

end Sun281

namespace Sun281

private theorem square_gap_div_add {a b : ℕ} (hab : a ≤ b) (hd : 24 ∣ b^2 - a^2) :
    a^2 + 24 * ((b^2 - a^2) / 24) = b^2 := by
  have hsq : a^2 ≤ b^2 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mpr hab
  rw [Nat.mul_div_cancel' hd, Nat.add_comm, Nat.sub_add_cancel hsq]

/-- An offset from two square roots is a primitive offset times a fourth power. -/
theorem offset_iff (c : ℕ) :
    (∃ x y : ℕ, c = x^2 + y^2 ∧ IsSquare x ∧ IsSquare (x + 24*y)) ↔
    ∃ r s k : ℕ, r.Coprime s ∧ r ≤ s ∧
      (let m : ℕ := (if r%2 = s%2 then 1 else 4) * (if r%3 ≠ 0 ∧ s%3 ≠ 0 then 1 else 3)
       let x := (m*r)^2
       let y := ((m*s)^2 - x) / 24
       c = (x^2 + y^2) * k^4) := by
  constructor
  · rintro ⟨x, y, hc, ⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [← pow_two] at ha hb
    by_cases hb0 : b = 0
    · have hzero : x = 0 ∧ y = 0 := by simp [hb0] at hb; omega
      exact ⟨1, 1, 0, by decide, by decide, by simp [hc, hzero.1, hzero.2]⟩
    have hab : a ≤ b := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    obtain ⟨g, r, s, hg, hcop, har, hbs⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb0))
    rw [Nat.mul_comm r g] at har
    rw [Nat.mul_comm s g] at hbs
    have hrs : r ≤ s := (Nat.mul_le_mul_left_iff hg).mp (by rwa [har, hbs] at hab)
    have hgap : (g*s)^2 = (g*r)^2 + 24*y := by
      rw [← har, ← hbs, ← ha]
      exact hb.symm
    let m : ℕ := (if r%2 = s%2 then 1 else 4) * (if r%3 ≠ 0 ∧ s%3 ≠ 0 then 1 else 3)
    obtain ⟨k, hk : g = m*k⟩ := scale_dvd hcop hgap
    let x₀ := (m*r)^2
    let y₀ := ((m*s)^2 - x₀) / 24
    have hbase : x₀ + 24*y₀ = (m*s)^2 :=
      square_gap_div_add (Nat.mul_le_mul_left m hrs) (root_gap hcop hrs)
    have hx : x = x₀*k^2 := by
      rw [ha, har, hk]
      dsimp [x₀]
      ring
    have hscaled : x + 24*y = (m*s)^2*k^2 := by
      rw [hb, hbs, hk]
      ring
    have hy : y = y₀*k^2 := by
      have heq : x + 24*y = x + 24*(y₀*k^2) := by
        calc
          x + 24*y = (m*s)^2*k^2 := hscaled
          _ = (x₀ + 24*y₀)*k^2 := by rw [hbase]
          _ = x + 24*(y₀*k^2) := by rw [hx]; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) (Nat.add_left_cancel heq)
    refine ⟨r, s, k, hcop, hrs, ?_⟩
    change c = (x₀^2 + y₀^2)*k^4
    rw [hc, hx, hy]
    ring
  · rintro ⟨r, s, k, hcop, hrs, hc⟩
    let m : ℕ := (if r%2 = s%2 then 1 else 4) * (if r%3 ≠ 0 ∧ s%3 ≠ 0 then 1 else 3)
    let x₀ := (m*r)^2
    let y₀ := ((m*s)^2 - x₀) / 24
    change c = (x₀^2 + y₀^2)*k^4 at hc
    have hbase : x₀ + 24*y₀ = (m*s)^2 :=
      square_gap_div_add (Nat.mul_le_mul_left m hrs) (root_gap hcop hrs)
    refine ⟨x₀*k^2, y₀*k^2, ?_, ?_, ?_⟩
    · rw [hc]
      ring
    · refine ⟨m*r*k, ?_⟩
      dsimp [x₀]
      ring
    · refine ⟨m*s*k, ?_⟩
      calc
        x₀*k^2 + 24*(y₀*k^2) = (x₀ + 24*y₀)*k^2 := by ring
        _ = (m*s*k)*(m*s*k) := by rw [hbase]; ring
end Sun281

namespace Sun281

/-- A positive point on a primitive ray below `n` bounds its root and scale. -/
theorem ray_bounds {n r s k : ℕ} (hc : r.Coprime s) (hrs : r ≤ s) (hk : 0 < k) :
    let m : ℕ := (if r % 2 = s % 2 then 1 else 4) *
      (if r % 3 ≠ 0 ∧ s % 3 ≠ 0 then 1 else 3)
    let x := (m * r) ^ 2
    let y := ((m * s) ^ 2 - x) / 24
    let C := x ^ 2 + y ^ 2
    0 < C → C * k ^ 4 ≤ n → s ≤ (25 * n.sqrt).sqrt ∧ k ≤ n.sqrt.sqrt := by
  intro m x y C hC hn
  have hgap : 24 ∣ (m * s) ^ 2 - x := root_gap hc hrs
  have hmul : y * 24 = (m * s) ^ 2 - x := Nat.div_mul_cancel hgap
  have hxs : x ≤ (m * s) ^ 2 := by
    dsimp only [x]
    gcongr
  have heq : (m * s) ^ 2 = x + 24 * y := by omega
  have hk4 : 0 < k ^ 4 := pow_pos hk _
  have hCn : C ≤ n :=
    (Nat.le_mul_of_pos_right C hk4).trans hn
  have hk4n : k ^ 4 ≤ n :=
    (Nat.le_mul_of_pos_left (k ^ 4) hC).trans hn
  have hx : x ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    simpa only [← pow_two] using (show x ^ 2 ≤ n from
      (Nat.le_add_right (x ^ 2) (y ^ 2)).trans hCn)
  have hy : y ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    simpa only [← pow_two] using (show y ^ 2 ≤ n from
      (Nat.le_add_left (y ^ 2) (x ^ 2)).trans hCn)
  have hm : 0 < m := by
    dsimp only [m]
    split_ifs <;> decide
  have hsm : s ≤ m * s := Nat.le_mul_of_pos_left s hm
  have hsSq : s * s ≤ (m * s) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hsm hsm
  have hmsSq : (m * s) ^ 2 ≤ 25 * n.sqrt := by omega
  have hkSq : k ^ 2 ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    have hpow : (k ^ 2) ^ 2 ≤ n := calc
      (k ^ 2) ^ 2 = k ^ 4 := by ring
      _ ≤ n := hk4n
    simpa only [pow_two] using hpow
  exact ⟨Nat.le_sqrt.mpr (hsSq.trans hmsSq), Nat.le_sqrt.mpr (by
    simpa only [← pow_two] using hkSq)⟩

end Sun281

namespace Sun281

/-- A prime of odd valuation below four cannot divide the scale when the offset
has even valuation at every prime in its support. -/
theorem scale_avoids_bad {n c k t q : ℕ} (hn : n = c * k ^ 4 + t)
    (hp : q.Prime) (h4 : ¬ q ^ 4 ∣ n) (hodd : Odd (padicValNat q n))
    (ht : q ∈ t.primeFactors → Even (padicValNat q t)) : ¬ q ∣ k := by
  intro hk
  have hscaled : q ^ 4 ∣ c * k ^ 4 := by
    obtain ⟨u, rfl⟩ := hk
    rw [mul_pow, mul_left_comm]
    exact dvd_mul_right _ _
  have hn0 : n ≠ 0 := fun h => h4 (h ▸ dvd_zero _)
  have ht0 : t ≠ 0 := by
    intro h
    exact h4 (by simpa [hn, h] using hscaled)
  have hvaluation : padicValNat q n < 4 :=
    lt_of_not_ge (fun h => h4 ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).2 h))
  have htransfer (e : ℕ) (he : e ≤ 4) : q ^ e ∣ n ↔ q ^ e ∣ t := by
    rw [hn]
    exact (Nat.dvd_add_iff_right ((pow_dvd_pow q he).trans hscaled)).symm
  have hle : padicValNat q n ≤ padicValNat q t := by
    apply (padicValNat_dvd_iff_le_of_ne_one hp.ne_one ht0).1
    exact (htransfer _ hvaluation.le).1
      ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).2 le_rfl)
  have hlt : padicValNat q t < padicValNat q n + 1 := by
    apply lt_of_not_ge
    intro h
    have hdvd := (htransfer _ hvaluation).2
      ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one ht0).2 h)
    exact (Nat.not_succ_le_self _)
      ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).1 hdvd)
  have hval : padicValNat q n = padicValNat q t :=
    le_antisymm hle (Nat.le_of_lt_succ hlt)
  apply Nat.not_even_iff_odd.2 hodd
  rw [hval]
  by_cases hqt : q ∣ t
  · exact ht (Nat.mem_primeFactors.mpr ⟨hp, hqt, ht0⟩)
  · simp [padicValNat.eq_zero_of_not_dvd hqt]

end Sun281

namespace OMA.R_OeisA281976_conjecture_R1_H2_R1

open OeisA281976

private theorem split_offset (n : ℕ) : A n ↔
    ∃ c : ℕ, c ≤ n ∧ (∃ x y : ℕ, c = x^2 + y^2 ∧ IsSquare x ∧ IsSquare (x+24*y)) ∧
      ∀ q ∈ (n-c).primeFactors, q % 4 = 3 → Even (padicValNat q (n-c)) := by
  constructor
  · rintro ⟨x, y, z, w, hn, _, hx, hy⟩
    refine ⟨x^2+y^2, by omega, ⟨x, y, rfl, hx, hy⟩, Nat.eq_sq_add_sq_iff.mp ?_⟩
    exact ⟨z, w, by omega⟩
  · rintro ⟨c, hc, ⟨x, y, he, hx, hy⟩, hrem⟩
    obtain ⟨z, w, hzw⟩ := Nat.eq_sq_add_sq_iff.mpr hrem
    rcases le_total z w with h | h
    · exact ⟨x, y, z, w, by omega, h, hx, hy⟩
    · exact ⟨x, y, w, z, by omega, h, hx, hy⟩

/-- The finite part of the even fourth-power-free case. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 20000 → n % 2 = 0 →
    (∀ p : ℕ, p.Prime → ¬ p^4 ∣ n) → A n

/-- For a number with a two-square obstruction, find a primitive offset and fourth-power scale
within explicit bounds. The scale avoids every obstructing prime of the original number. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → n % 2 = 0 →
    (∀ p : ℕ, p.Prime → ¬ p^4 ∣ n) →
    (¬ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) →
    ∃ r s k : ℕ, r.Coprime s ∧ r ≤ s ∧ s ≤ (25*n.sqrt).sqrt ∧
      0 < k ∧ k ≤ n.sqrt.sqrt ∧
      (∀ q ∈ n.primeFactors, q % 4 = 3 → Odd (padicValNat q n) → ¬ q ∣ k) ∧
      (let m : ℕ := (if r%2=s%2 then 1 else 4)*(if r%3≠0 ∧ s%3≠0 then 1 else 3)
       let x := (m*r)^2
       let y := ((m*s)^2-x)/24
       let c := (x^2+y^2)*k^4
       c ≤ n ∧ ∀ q ∈ (n-c).primeFactors, q%4=3 → Even (padicValNat q (n-c)))

/-- Every representation of an obstructed integer admits the bounded primitive parameters. -/
theorem necessary (h : OMA.R_OeisA281976_conjecture_R1.H2) : H2 := by
  intro n _ he h4 hbad
  obtain ⟨c, hcn, hoff, ht⟩ := (split_offset n).mp (h n he h4)
  have hcpos : 0 < c := by
    by_contra! hzero
    have : c = 0 := by omega
    exact hbad (by simpa [this] using ht)
  obtain ⟨r, s, k, hcop, hrs, hck⟩ := (Sun281.offset_iff c).mp hoff
  let m : ℕ := (if r%2=s%2 then 1 else 4)*(if r%3≠0 ∧ s%3≠0 then 1 else 3)
  let x := (m*r)^2
  let y := ((m*s)^2-x)/24
  let C := x^2+y^2
  change c = C*k^4 at hck
  have hk : 0 < k := by by_contra! hz; simp [show k=0 by omega] at hck; omega
  have hC : 0 < C := by by_contra! hz; simp [show C=0 by omega] at hck; omega
  obtain ⟨hsb, hkb⟩ := Sun281.ray_bounds hcop hrs hk hC (hck ▸ hcn)
  refine ⟨r,s,k,hcop,hrs,hsb,hk,hkb,?_,?_⟩
  · intro q hq hq4 ho
    have hp := Nat.prime_of_mem_primeFactors hq
    have hn : n = C*k^4 + (n-c) := by omega
    exact Sun281.scale_avoids_bad hn hp (h4 q hp) ho (fun hqt => ht q hqt hq4)
  · subst c
    exact ⟨hcn, ht⟩

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R1.H2 := by
  intro hf ht n he h4
  by_cases hsmall : n ≤ 20000
  · exact hf n hsmall he h4
  by_cases hs : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)
  · apply (split_offset n).mpr
    exact ⟨0, Nat.zero_le _, ⟨0,0,by decide,⟨0,rfl⟩,⟨0,rfl⟩⟩, by simpa using hs⟩
  obtain ⟨r,s,k,hcop,hrs,_,_,_,_,hrem⟩ := ht n (by omega) he h4 hs
  let m : ℕ := (if r%2=s%2 then 1 else 4)*(if r%3≠0 ∧ s%3≠0 then 1 else 3)
  let x := (m*r)^2
  let y := ((m*s)^2-x)/24
  let c := (x^2+y^2)*k^4
  apply (split_offset n).mpr
  exact ⟨c, hrem.1, (Sun281.offset_iff c).mpr ⟨r,s,k,hcop,hrs,rfl⟩, hrem.2⟩

/-- The finite and unbounded arithmetic conditions together are exact. -/
theorem cases_iff : OMA.R_OeisA281976_conjecture_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨fun n _ => h n, necessary h⟩, fun h => main h.1 h.2⟩

end OMA.R_OeisA281976_conjecture_R1_H2_R1
