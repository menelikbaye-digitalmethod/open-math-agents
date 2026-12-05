import OMAReductions.R_Erdos665_erdos_665_R2
import Mathlib

-- Reduction Erdos665.erdos_665.R2.H1.R1
-- Credit: @Cameron-Lyons

/-!
For every prime-power order, the conic points [1:t:t²] meet each line in at
most two points. It suffices to find a plane in bounded windows containing
no prime power, and to control the line load at realizable non-prime-power
orders. Arbitrarily long clusters of non-prime-power plane orders are a
necessary condition for the parent step.

The conic follows Erdős and Larson (1982), pp. 130–131. The plane-order
calculation adapts @BulletproofXXII's proof of the prime-power existence
variant of Erdős 723 (upstream commit ded2c06599).
-/

namespace Erdos665Arc

open Configuration Projectivization
open scoped LinearAlgebra.Projectivization

variable {K : Type} [Field K]

private theorem no_three {A B C x y z : K} (hx : A+x*B+x^2*C=0)
    (hy : A+y*B+y^2*C=0) (hz : A+z*B+z^2*C=0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : A=0 ∧ B=0 ∧ C=0 := by
  have fact {u v : K} (hu : A+u*B+u^2*C=0) (hv : A+v*B+v^2*C=0)
      (hne : u ≠ v) : B + (u+v)*C = 0 := by
    have hh : (u-v)*(B+(u+v)*C) = 0 := by linear_combination hu - hv
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
  have h₁ := fact hx hy hxy
  have h₂ := fact hx hz hxz
  have h₃ : (y-z)*C = 0 := by linear_combination h₁ - h₂
  have hC := (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hyz)
  subst C
  simp_all

open scoped Classical in
theorem field_arc (K : Type) [Field K] [Fintype K] :
    ∃ A : Finset (ℙ K (Fin 3 → K)), A.card = Fintype.card K ∧
      ∀ l : ℙ K (Fin 3 → K), (A.filter (· ∈ l)).card ≤ 2 := by
  classical
  let parabola : K ↪ ℙ K (Fin 3 → K) := {
    toFun := fun x => mk K ![1, x, x^2] (by simp)
    inj' := by
      intro x y h
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
      have ha0 := congrFun ha 0
      have ha1 := congrFun ha 1
      simp at ha0 ha1
      simpa [ha0] using ha1.symm }
  refine ⟨Finset.univ.map parabola, by simp, ?_⟩
  intro l
  induction l using Projectivization.ind with
  | h l hl =>
    rw [Finset.filter_map, Finset.card_map]
    by_contra! hlarge
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hlarge
    have hroot (u : K) (hu : parabola u ∈ mk K l hl) :
        l 0 + u * l 1 + u^2 * l 2 = 0 := by
      change (mk K ![1, u, u^2] (by simp)).orthogonal (mk K l hl) at hu
      simpa [orthogonal_mk, dotProduct, Fin.sum_univ_three] using hu
    have ⟨h0,h1,h2⟩ := no_three (hroot x (Finset.mem_filter.mp hx).2)
      (hroot y (Finset.mem_filter.mp hy).2) (hroot z (Finset.mem_filter.mp hz).2) hxy hxz hyz
    apply hl
    funext i
    fin_cases i <;> assumption

open scoped Classical in
theorem prime_power_arc {n : ℕ} (hn : IsPrimePow n) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (_ : ProjectivePlane P L),
      ProjectivePlane.order P L = n ∧
      ∃ A : Finset P, A.card = n ∧ ∀ l : L, (A.filter (· ∈ l)).card ≤ 2 := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let P := ℙ K (Fin 3 → K)
  let : Fintype P := Fintype.ofFinite P
  let : Fintype K := Fintype.ofFinite K
  have cK : Fintype.card K = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  obtain ⟨A,hA,hcap⟩ := field_arc K
  refine ⟨P, P, inferInstance, inferInstance, inferInstance, inferInstance, ?_, A, hA.trans cK, hcap⟩
  have pts := Projectivization.card_of_finrank K (Fin 3 → K)
    (by simp : Module.finrank K (Fin 3 → K) = 3)
  change Nat.card P = _ at pts
  rw [Nat.card_eq_fintype_card, ProjectivePlane.card_points P P, GaloisField.card p k hk.ne'] at pts
  exact (strictMono_nat_of_lt_succ (f := fun q : ℕ => q ^ 2 + q + 1)
    (fun q => by nlinarith)).injective
    (by simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using pts)

end Erdos665Arc

namespace Erdos665Gap

private theorem not_primePow_of_coprime_mul {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) : ¬ IsPrimePow (a * b) := by
  intro hp
  rcases (hc.isPrimePow_dvd_mul hp).mp dvd_rfl with h | h
  · exact (not_le.mpr (lt_mul_of_one_lt_right (by omega : 0 < a) hb))
      (Nat.le_of_dvd (by omega) h)
  · exact (not_le.mpr (lt_mul_of_one_lt_left (by omega : 0 < b) ha))
      (Nat.le_of_dvd (by omega) h)

/-- Intervals free of prime powers occur arbitrarily far out for every fixed width. -/
theorem primePowerGaps (B N : ℕ) :
    ∃ m ≥ N, ∀ q : ℕ, m ≤ q → q ≤ m + B → ¬ IsPrimePow q := by
  let F := (B + 2).factorial * (N + 1)
  have hf : 0 < (B + 2).factorial := Nat.factorial_pos _
  have hF : 0 < F := Nat.mul_pos hf (by omega)
  have scale : N + 1 ≤ F := Nat.le_mul_of_pos_left _ hf
  refine ⟨F * F + 2, by have := Nat.le_mul_of_pos_right F hF; omega, ?_⟩
  intro q hlo hhi
  let d := q - F * F
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdB : d ≤ B + 2 := by dsimp [d]; omega
  have hqd : q = F * F + d := by dsimp [d]; omega
  have hdF : d ∣ F := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) hdB) _
  obtain ⟨t, ht⟩ := hdF
  have htpos : 0 < t := by
    by_contra! hz
    have ht0 : t = 0 := by omega
    simp [ht0] at ht
    omega
  have factor : q = d * (d * (t * t) + 1) := by rw [hqd, ht]; ring
  rw [factor]
  exact not_primePow_of_coprime_mul (by omega) (by have := Nat.mul_pos (by omega : 0 < d)
                                                        (Nat.mul_pos htpos htpos); omega)
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (Nat.coprime_one_right _))

end Erdos665Gap


namespace OMA.R_Erdos665_erdos_665_R2_H1_R1

open Configuration
open scoped Classical

/-- Only windows free of prime powers require a new plane-existence result. -/
def H1 : Prop :=
  ∃ B M : ℕ, ∀ m ≥ M,
    (∀ q : ℕ, m ≤ q → q ≤ m + B → ¬ IsPrimePow q) →
    ∃ q : ℕ, m ≤ q ∧ q ≤ m + B ∧ (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q)

/-- Geometric problem at non-prime-power orders. At each sufficiently large
realized order, some plane of that order supports a uniformly bounded cap. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ q ≥ N, ¬ IsPrimePow q → (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q) → (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q ∧
        ∃ A : Finset P, A.card = q ∧ ∀ l : L, (A.filter (· ∈ l)).card ≤ K)

/-- The order-existence hypothesis is necessary for the original bounded-load statement. -/
theorem windows_of_parent (h : OMA.R_Erdos665_erdos_665_R2.H1) : H1 := by
  obtain ⟨K, B, M, h⟩ := h
  refine ⟨B, M, ?_⟩
  intro m hm _
  obtain ⟨P, L, mem, fp, fl, plane, hl, hu, _⟩ := h m hm
  exact ⟨ProjectivePlane.order P L, hl, hu, P, L, mem, fp, fl, plane, rfl⟩

/-- In fact H1 forces clusters of arbitrarily many distinct non-prime-power
orders arbitrarily far out, with uniformly bounded gaps inside each cluster. -/
theorem nonPrimePowerClusters (h : H1) :
    ∃ B : ℕ, ∀ t N : ℕ, ∃ m ≥ N, ∃ f : Fin t → ℕ, StrictMono f ∧
      ∀ i, m + i.val * (B + 1) ≤ f i ∧ f i ≤ m + i.val * (B + 1) + B ∧
        ¬ IsPrimePow (f i) ∧ (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = f i) := by
  classical
  obtain ⟨B, M, windows⟩ := h
  refine ⟨B, ?_⟩
  intro t N
  obtain ⟨m, hm, gap⟩ := Erdos665Gap.primePowerGaps (t * (B + 1) + B) (max M N)
  have bin (i : Fin t) : ∃ q, m + i.val * (B + 1) ≤ q ∧
      q ≤ m + i.val * (B + 1) + B ∧ ¬ IsPrimePow q ∧ (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q) := by
    have hb := Nat.mul_le_mul_right (B + 1) i.isLt.le
    have inner (q : ℕ) (hl : m + i.val * (B + 1) ≤ q)
        (hu : q ≤ m + i.val * (B + 1) + B) : ¬ IsPrimePow q :=
      gap q (by omega) (by omega)
    obtain ⟨q, hl, hu, realized⟩ := windows _ (by omega) inner
    exact ⟨q, hl, hu, inner q hl hu, realized⟩
  choose f hf using bin
  refine ⟨m, by omega, f, ?_, hf⟩
  intro i j hij
  have hstep : (i.val + 1) * (B + 1) ≤ j.val * (B + 1) :=
    Nat.mul_le_mul_right (B + 1) (show i.val + 1 ≤ j.val from hij)
  rw [Nat.add_mul, one_mul] at hstep
  have hi := (hf i).2.1
  have hj := (hf j).1
  omega

theorem main : H1 → H2 → OMA.R_Erdos665_erdos_665_R2.H1 := by
  classical
  rintro ⟨B, M, windows⟩ ⟨K, N, caps⟩
  refine ⟨max 2 K, B, max M N, ?_⟩
  intro m hm
  have pack {q k : ℕ} (hl : m ≤ q) (hu : q ≤ m + B) (hk : k ≤ max 2 K)
      (h : (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q ∧
        ∃ A : Finset P, A.card = q ∧ ∀ l : L, (A.filter (· ∈ l)).card ≤ k)) : ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P)
          (_ : Fintype L) (_ : ProjectivePlane P L),
        let o := ProjectivePlane.order P L
        m ≤ o ∧ o ≤ m + B ∧ ∃ A : Finset P, A.card = o ∧
          ∀ l : L, (A.filter (· ∈ l)).card ≤ max 2 K := by
    obtain ⟨P, L, mem, fp, fl, plane, rfl, A, hA, hcap⟩ := h
    exact ⟨P, L, mem, fp, fl, plane, hl, hu, A, hA, fun l => (hcap l).trans hk⟩
  by_cases has : ∃ q : ℕ, m ≤ q ∧ q ≤ m + B ∧ IsPrimePow q
  · obtain ⟨q, hl, hu, hq⟩ := has
    exact pack hl hu (le_max_left ..) (Erdos665Arc.prime_power_arc hq)
  · have gap (q : ℕ) (hl : m ≤ q) (hu : q ≤ m + B) : ¬ IsPrimePow q :=
      fun hp => has ⟨q, hl, hu, hp⟩
    obtain ⟨q, hl, hu, hq⟩ := windows m (by omega) gap
    exact pack hl hu (le_max_right ..) (caps q (by omega) (gap q hl hu) hq)

end OMA.R_Erdos665_erdos_665_R2_H1_R1
