import OMAReductions.R_Erdos425_erdos_425_parts_i_R1
import Mathlib

/-!
# Erdős Problem 425 (Part i, R1.H2): Lower Bound for Distinct Pairwise Products

-- Credit: @carterleffen

We prove `OMA.R_Erdos425_erdos_425_parts_i_R1.H2`, establishing the Erdős (1969) lower bound
`F(n) - π(n) ≥ c * n^(3/4) * (log n)^(-3/2)` for all sufficiently large `n`.

## Proof Overview
1. Given `n` and a prime `q` with `2 * q^2 ≤ π(⌊√n⌋)`, select two disjoint families
   `p : (ZMod q)^2 → ℕ` and `r : (ZMod q)^2 → ℕ` of distinct primes `≤ ⌊√n⌋`.
2. Let `L` be the primes in `(⌊√n⌋, n]` and let `B` be the `q^3` products
   `p(x, a*x + b) * r(a, b)` for `(a, b, x) ∈ (ZMod q)^3`.
3. Unique factorization and the fact that two distinct lines in the affine plane `(ZMod q)^2`
   intersect in at most one point imply `PairProductDistinct (L ∪ B)`.
4. Thus `F(n) - π(n) ≥ q^3 - π(⌊√n⌋)`.
5. Using Chebyshev's lower bound `Chebyshev.pi_ge` and Bertrand's postulate
   `Nat.exists_prime_lt_and_le_two_mul`, we choose `q ≍ n^(1/4) / (log n)^(1/2)` and conclude
   since `π(⌊√n⌋) ≤ √n = o(n^(3/4) * (log n)^(-3/2))`.
-/

namespace Erdos425H2

open Filter Finset Real Erdos425

/-- Any valid subset `A ⊆ {1, ..., n}` with distinct pairwise products satisfies
`A.card ≤ pairProductExtremal n`. -/
private lemma card_le_pairProductExtremal {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 n) (hdist : PairProductDistinct A) :
    A.card ≤ pairProductExtremal n := by
  classical
  unfold pairProductExtremal
  have hcard : A.card ≤ n := by
    calc
      A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by simp
  exact Nat.le_findGreatest hcard ⟨A, hsub, hdist, rfl⟩

/-- Unique factorization for a product of two primes. -/
private lemma prime_pair_eq {a b c d : ℕ}
    (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : a * b = c * d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hdvd : a ∣ c * d := ⟨b, h.symm⟩
  rcases ha.dvd_mul.mp hdvd with hac | had
  · have h1 : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp hac
    subst h1
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos h⟩
  · have h1 : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp had
    subst h1
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos (by linarith)⟩

/-- Unique factorization for `(p₁ * r₁) * (p₂ * r₂) = (p₃ * r₃) * (p₄ * r₄)` when all `pᵢ, rⱼ`
are prime and no `pᵢ` equals any `rⱼ`. -/
private lemma prime_quad_split {p₁ r₁ p₂ r₂ p₃ r₃ p₄ r₄ : ℕ}
    (hp₁ : p₁.Prime) (hr₁ : r₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hr₃ : r₃.Prime) (hp₄ : p₄.Prime) (hr₄ : r₄.Prime)
    (hdisj : ∀ p ∈ ({p₁, p₂} : Finset ℕ), ∀ r ∈ ({r₃, r₄} : Finset ℕ), p ≠ r)
    (h : (p₁ * r₁) * (p₂ * r₂) = (p₃ * r₃) * (p₄ * r₄)) :
    ((p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃)) ∧
      ((r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)) := by
  have hp1_dvd : p₁ ∣ (p₃ * p₄) * (r₃ * r₄) := ⟨p₂ * (r₁ * r₂), by linarith⟩
  have hp1_p34 : p₁ ∣ p₃ * p₄ := by
    rcases hp₁.dvd_mul.mp hp1_dvd with h' | h'
    · exact h'
    · rcases hp₁.dvd_mul.mp h' with h3 | h4
      · exact False.elim
          (hdisj p₁ (by simp) r₃ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₁ hr₃).mp h3))
      · exact False.elim
          (hdisj p₁ (by simp) r₄ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₁ hr₄).mp h4))
  have hp1_eq : p₁ = p₃ ∨ p₁ = p₄ := by
    rcases hp₁.dvd_mul.mp hp1_p34 with h3 | h4
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp h3)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₁ hp₄).mp h4)
  rcases hp1_eq with rfl | rfl
  · have hrem : p₂ * (r₁ * r₂) = p₄ * (r₃ * r₄) :=
      Nat.eq_of_mul_eq_mul_left hp₁.pos (by linarith)
    have hp2_dvd : p₂ ∣ p₄ * (r₃ * r₄) := ⟨r₁ * r₂, hrem.symm⟩
    have hp2_eq : p₂ = p₄ := by
      rcases hp₂.dvd_mul.mp hp2_dvd with h4 | h34
      · exact (Nat.prime_dvd_prime_iff_eq hp₂ hp₄).mp h4
      · rcases hp₂.dvd_mul.mp h34 with h3 | h4
        · exact False.elim
            (hdisj p₂ (by simp) r₃ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₂ hr₃).mp h3))
        · exact False.elim
            (hdisj p₂ (by simp) r₄ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₂ hr₄).mp h4))
    subst hp2_eq
    have hr_eq : r₁ * r₂ = r₃ * r₄ := Nat.eq_of_mul_eq_mul_left hp₂.pos hrem
    exact ⟨Or.inl ⟨rfl, rfl⟩, prime_pair_eq hr₁ hr₃ hr₄ hr_eq⟩
  · have hrem : p₂ * (r₁ * r₂) = p₃ * (r₃ * r₄) :=
      Nat.eq_of_mul_eq_mul_left hp₁.pos (by linarith)
    have hp2_dvd : p₂ ∣ p₃ * (r₃ * r₄) := ⟨r₁ * r₂, hrem.symm⟩
    have hp2_eq : p₂ = p₃ := by
      rcases hp₂.dvd_mul.mp hp2_dvd with h3 | h34
      · exact (Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h3
      · rcases hp₂.dvd_mul.mp h34 with h3 | h4
        · exact False.elim
            (hdisj p₂ (by simp) r₃ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₂ hr₃).mp h3))
        · exact False.elim
            (hdisj p₂ (by simp) r₄ (by simp) ((Nat.prime_dvd_prime_iff_eq hp₂ hr₄).mp h4))
    subst hp2_eq
    have hr_eq : r₁ * r₂ = r₃ * r₄ := Nat.eq_of_mul_eq_mul_left hp₂.pos hrem
    exact ⟨Or.inr ⟨rfl, rfl⟩, prime_pair_eq hr₁ hr₃ hr₄ hr_eq⟩

/-- Two lines `y = a₁ x + b₁` and `y = a₂ x + b₂` in the affine plane over `ZMod q` (`q` prime)
that agree at `x₁` and `x₂` must either be the same line or satisfy `x₁ = x₂`. -/
private lemma affine_lines_c4_free {q : ℕ} [Fact q.Prime] {a₁ b₁ x₁ a₂ b₂ x₂ : ZMod q}
    (h1 : a₁ * x₁ + b₁ = a₂ * x₁ + b₂) (h2 : a₁ * x₂ + b₁ = a₂ * x₂ + b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ x₁ = x₂ := by
  have hmul : (a₁ - a₂) * (x₁ - x₂) = 0 := by
    calc
      (a₁ - a₂) * (x₁ - x₂)
          = (a₁ * x₁ + b₁ - (a₂ * x₁ + b₂)) - (a₁ * x₂ + b₁ - (a₂ * x₂ + b₂)) := by ring
      _ = 0 := by rw [h1, h2, sub_self, sub_self, sub_self]
  rcases mul_eq_zero.mp hmul with ha | hx
  · left
    have ha' : a₁ = a₂ := sub_eq_zero.mp ha
    subst ha'
    exact ⟨rfl, add_left_cancel h1⟩
  · right
    exact sub_eq_zero.mp hx

/-- Erdős (1969) affine-plane prime-product construction: if `q` is prime and
`2 * q^2 ≤ π(⌊√n⌋)`, then `π(n) + q^3 ≤ F(n) + π(⌊√n⌋)`. -/
private theorem erdos_affine_plane_lower_bound {n q : ℕ} (hq : q.Prime)
    (h2q : 2 * q ^ 2 ≤ Nat.primeCounting (Nat.sqrt n)) :
    Nat.primeCounting n + q ^ 3 ≤ pairProductExtremal n + Nat.primeCounting (Nat.sqrt n) := by
  have : Fact q.Prime := ⟨hq⟩
  set m : ℕ := Nat.sqrt n
  let S : Finset ℕ := Nat.primesLE m
  have hScard : S.card = Nat.primeCounting m := Nat.primesLE_card_eq_primeCounting m
  let I := Bool × ZMod q × ZMod q
  have hIcard : Fintype.card I = 2 * q ^ 2 := by
    simp [I, Fintype.card_prod, ZMod.card, sq]
  have hle : Fintype.card I ≤ S.card := by omega
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eS : S ≃ Fin S.card := S.equivFin
  let φ : I → ℕ := fun z => (eS.symm (Fin.castLE hle (eI z))).1
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ h
    have hsub : eS.symm (Fin.castLE hle (eI z₁)) = eS.symm (Fin.castLE hle (eI z₂)) :=
      Subtype.ext h
    have hfin : Fin.castLE hle (eI z₁) = Fin.castLE hle (eI z₂) := eS.symm.injective hsub
    exact eI.injective (Fin.castLE_injective hle hfin)
  have hφ_mem : ∀ z : I, φ z ∈ S := fun z => (eS.symm (Fin.castLE hle (eI z))).2
  let p : ZMod q → ZMod q → ℕ := fun x y => φ (false, x, y)
  let r : ZMod q → ZMod q → ℕ := fun a b => φ (true, a, b)
  have hp_prime : ∀ x y, (p x y).Prime := fun x y => Nat.prime_of_mem_primesLE (hφ_mem (false, x, y))
  have hr_prime : ∀ a b, (r a b).Prime := fun a b => Nat.prime_of_mem_primesLE (hφ_mem (true, a, b))
  have hp_le : ∀ x y, p x y ≤ m := fun x y => Nat.le_of_mem_primesLE (hφ_mem (false, x, y))
  have hr_le : ∀ a b, r a b ≤ m := fun a b => Nat.le_of_mem_primesLE (hφ_mem (true, a, b))
  have hp_ne_r : ∀ x y a b, p x y ≠ r a b := by
    intro x y a b h
    have h' : (false, x, y) = (true, a, b) := hφ_inj h
    simp only [Prod.mk.injEq, Bool.false_eq_true, false_and] at h'
  have hp_inj : ∀ {x₁ y₁ x₂ y₂}, p x₁ y₁ = p x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    have h' : (false, x₁, y₁) = (false, x₂, y₂) := hφ_inj h
    simp only [Prod.mk.injEq, true_and] at h'
    exact h'
  have hr_inj : ∀ {a₁ b₁ a₂ b₂}, r a₁ b₁ = r a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have h' : (true, a₁, b₁) = (true, a₂, b₂) := hφ_inj h
    simp only [Prod.mk.injEq, true_and] at h'
    exact h'
  let g : ZMod q × ZMod q × ZMod q → ℕ := fun t => p t.2.2 (t.1 * t.2.2 + t.2.1) * r t.1 t.2.1
  have hg_inj : Function.Injective g := by
    rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩ h
    dsimp only [g] at h
    have hpr := prime_pair_eq (hp_prime x₁ (a₁ * x₁ + b₁))
      (hp_prime x₂ (a₂ * x₂ + b₂)) (hr_prime a₂ b₂) h
    rcases hpr with ⟨hp_eq, hr_eq⟩ | ⟨hp_eq, _⟩
    · obtain ⟨hx, _⟩ := hp_inj hp_eq
      obtain ⟨ha, hb⟩ := hr_inj hr_eq
      subst ha; subst hb; subst hx; rfl
    · exact False.elim (hp_ne_r _ _ _ _ hp_eq)
  let L : Finset ℕ := Nat.primesLE n \ S
  let B : Finset ℕ := Finset.univ.image g
  let A : Finset ℕ := L ∪ B
  have hL_mem : ∀ {s}, s ∈ L → s.Prime ∧ m < s ∧ s ≤ n := by
    intro s hs
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hs
    refine ⟨hs.1.2, ?_, hs.1.1⟩
    by_contra hle'
    exact hs.2 ⟨Nat.le_of_not_lt hle', hs.1.2⟩
  have hL_not_dvd_B : ∀ {s u}, s ∈ L → u ∈ B → ¬ s ∣ u := by
    intro s u hs hu hdvd
    obtain ⟨hs_prime, hm_lt, _⟩ := hL_mem hs
    rcases Finset.mem_image.mp hu with ⟨⟨a, b, x⟩, _, rfl⟩
    dsimp only [g] at hdvd
    rcases hs_prime.dvd_mul.mp hdvd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hs_prime (hp_prime x (a * x + b))).mp h1
      have := hp_le x (a * x + b)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hs_prime (hr_prime a b)).mp h2
      have := hr_le a b
      omega
  have hdisj_LB : Disjoint L B := by
    rw [Finset.disjoint_left]
    intro s hsL hsB
    exact hL_not_dvd_B hsL hsB dvd_rfl
  have hA_sub : A ⊆ Finset.Icc 1 n := by
    intro u hu
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hu with huL | huB
    · obtain ⟨hp', _, hle'⟩ := hL_mem huL
      exact ⟨hp'.one_le, hle'⟩
    · rcases Finset.mem_image.mp huB with ⟨⟨a, b, x⟩, _, rfl⟩
      dsimp only [g]
      have h1 : 1 ≤ p x (a * x + b) * r a b :=
        Nat.mul_pos (hp_prime _ _).pos (hr_prime _ _).pos
      have h2 : p x (a * x + b) * r a b ≤ n :=
        calc
          p x (a * x + b) * r a b ≤ m * m := Nat.mul_le_mul (hp_le _ _) (hr_le _ _)
          _ ≤ n := Nat.sqrt_le n
      exact ⟨h1, h2⟩
  have hpair_unordered : ∀ {u v w z : ℕ},
      u ∈ A → v ∈ A → w ∈ A → z ∈ A → u * v = w * z →
      (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
    have hL_case : ∀ (u v w z : ℕ), u ∈ L → w ∈ A → z ∈ A → u * v = w * z →
        (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
      intro u v w z huL hwA hzA heq
      obtain ⟨hu_prime, _, _⟩ := hL_mem huL
      have hdvd : u ∣ w * z := ⟨v, heq.symm⟩
      rcases hu_prime.dvd_mul.mp hdvd with hdw | hdz
      · rcases Finset.mem_union.mp hwA with hwL | hwB
        · obtain ⟨hw_prime, _, _⟩ := hL_mem hwL
          have huw : u = w := (Nat.prime_dvd_prime_iff_eq hu_prime hw_prime).mp hdw
          subst huw
          exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hu_prime.pos heq⟩
        · exact False.elim (hL_not_dvd_B huL hwB hdw)
      · rcases Finset.mem_union.mp hzA with hzL | hzB
        · obtain ⟨hz_prime, _, _⟩ := hL_mem hzL
          have huz : u = z := (Nat.prime_dvd_prime_iff_eq hu_prime hz_prime).mp hdz
          subst huz
          exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hu_prime.pos (by linarith)⟩
        · exact False.elim (hL_not_dvd_B huL hzB hdz)
    intro u v w z huA hvA hwA hzA heq
    rcases Finset.mem_union.mp huA with huL | huB
    · exact hL_case u v w z huL hwA hzA heq
    · rcases Finset.mem_union.mp hvA with hvL | hvB
      · rcases hL_case v u w z hvL hwA hzA (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases Finset.mem_union.mp hwA with hwL | hwB
        · rcases hL_case w z u v hwL (Finset.mem_union_right _ huB)
            (Finset.mem_union_right _ hvB) heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases Finset.mem_union.mp hzA with hzL | hzB
          · rcases hL_case z w u v hzL (Finset.mem_union_right _ huB)
              (Finset.mem_union_right _ hvB) (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          · -- All four elements lie in B.
            rcases Finset.mem_image.mp huB with ⟨⟨a₁, b₁, x₁⟩, _, rfl⟩
            rcases Finset.mem_image.mp hvB with ⟨⟨a₂, b₂, x₂⟩, _, rfl⟩
            rcases Finset.mem_image.mp hwB with ⟨⟨a₃, b₃, x₃⟩, _, rfl⟩
            rcases Finset.mem_image.mp hzB with ⟨⟨a₄, b₄, x₄⟩, _, rfl⟩
            dsimp only [g] at heq ⊢
            have hdisj_pr : ∀ p' ∈ ({p x₁ (a₁ * x₁ + b₁), p x₂ (a₂ * x₂ + b₂)} : Finset ℕ),
                ∀ r' ∈ ({r a₃ b₃, r a₄ b₄} : Finset ℕ), p' ≠ r' := by
              intro p' hp' r' hr'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hr'
              rcases hp' with rfl | rfl <;> rcases hr' with rfl | rfl <;> exact hp_ne_r _ _ _ _
            have hsplit := prime_quad_split
              (hp_prime x₁ (a₁ * x₁ + b₁)) (hr_prime a₁ b₁)
              (hp_prime x₂ (a₂ * x₂ + b₂))
              (hp_prime x₃ (a₃ * x₃ + b₃)) (hr_prime a₃ b₃)
              (hp_prime x₄ (a₄ * x₄ + b₄)) (hr_prime a₄ b₄)
              hdisj_pr heq
            rcases hsplit with ⟨⟨hp13, hp24⟩ | ⟨hp14, hp23⟩, ⟨hr13, hr24⟩ | ⟨hr14, hr23⟩⟩
            · exact Or.inl ⟨by rw [hp13, hr13], by rw [hp24, hr24]⟩
            · obtain ⟨hx13, hy13⟩ := hp_inj hp13
              obtain ⟨hx24, hy24⟩ := hp_inj hp24
              obtain ⟨ha14, hb14⟩ := hr_inj hr14
              obtain ⟨ha23, hb23⟩ := hr_inj hr23
              subst hx13; subst hx24; subst ha14; subst hb14; subst ha23; subst hb23
              rcases affine_lines_c4_free hy13 hy24.symm with ⟨rfl, rfl⟩ | rfl
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨by rw [hy13], by rw [hy24]⟩
            · obtain ⟨hx14, hy14⟩ := hp_inj hp14
              obtain ⟨hx23, hy23⟩ := hp_inj hp23
              obtain ⟨ha13, hb13⟩ := hr_inj hr13
              obtain ⟨ha24, hb24⟩ := hr_inj hr24
              subst hx14; subst hx23; subst ha13; subst hb13; subst ha24; subst hb24
              rcases affine_lines_c4_free hy14 hy23.symm with ⟨rfl, rfl⟩ | rfl
              · exact Or.inr ⟨rfl, rfl⟩
              · exact Or.inl ⟨by rw [hy14], by rw [hy23]⟩
            · exact Or.inr ⟨by rw [hp14, hr14], by rw [hp23, hr23]⟩
  have hA_dist : PairProductDistinct A := by
    intro u v w z hu hv hw hz huv hwz heq
    rcases hpair_unordered hu hv hw hz heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  have hS_sub : S ⊆ Nat.primesLE n := Nat.primesLE_mono (Nat.sqrt_le_self n)
  have hL_card : L.card + S.card = (Nat.primesLE n).card := Finset.card_sdiff_add_card_eq_card hS_sub
  have hB_card : B.card = q ^ 3 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]
  have hA_card : A.card = L.card + q ^ 3 := by
    rw [Finset.card_union_of_disjoint hdisj_LB, hB_card]
  have hA_le : A.card ≤ pairProductExtremal n := card_le_pairProductExtremal hA_sub hA_dist
  have hn_card : (Nat.primesLE n).card = Nat.primeCounting n := Nat.primesLE_card_eq_primeCounting n
  omega

/-- Crude upper bound `π(m) ≤ m`. -/
private lemma primeCounting_le_self (m : ℕ) : Nat.primeCounting m ≤ m := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  calc
    ((Finset.Icc 1 m).filter Nat.Prime).card ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
    _ = m := by simp

/-- Existence of a prime `q` with `2 * q^2 ≤ M ≤ 8 * q^2` whenever `8 ≤ M`. -/
private lemma exists_prime_sq_between {M : ℕ} (hM : 8 ≤ M) :
    ∃ q : ℕ, q.Prime ∧ 2 * q ^ 2 ≤ M ∧ M ≤ 8 * q ^ 2 := by
  let K : ℕ := Nat.sqrt (M / 2)
  have hK_ge : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
  let k : ℕ := K / 2
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨q, hq_prime, hk_lt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  refine ⟨q, hq_prime, ?_, ?_⟩
  · have hqK : q ≤ K := by omega
    have hq2 : q ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hqK 2
    have hK2 : K ^ 2 ≤ M / 2 := by simpa [sq] using Nat.sqrt_le (M / 2)
    omega
  · have hK1 : K + 1 ≤ 2 * q := by omega
    have hM2 : M / 2 < (K + 1) * (K + 1) := Nat.lt_succ_sqrt (M / 2)
    have hsq : (K + 1) * (K + 1) ≤ (2 * q) * (2 * q) := Nat.mul_le_mul hK1 hK1
    have hM_div : M ≤ 2 * (M / 2) + 1 := by omega
    nlinarith

/-- For eventually large `n : ℕ`, Chebyshev's lower bound gives
`(log 2 / 2) * √n / log n ≤ π(⌊√n⌋)`. -/
private lemma eventually_primeCounting_sqrt_ge :
    ∀ᶠ n : ℕ in atTop,
      (Real.log 2 / 2) * Real.sqrt n / Real.log n ≤ (Nat.primeCounting (Nat.sqrt n) : ℝ) := by
  have hlog_littleO : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
      simpa using isLittleO_log_rpow_atTop (zero_lt_one (α := ℝ))
    have h2 : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x + 1) :=
      h1.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have h3 : (fun x : ℝ => x + 1) =O[atTop] (fun x : ℝ => x) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    exact h2.trans_isBigO h3
  have hbound := hlog_littleO.bound (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  have hsqrt_tendsto : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(Nat.ceil (max b 0)) ^ 2, fun n hn => ?_⟩
    have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have h2 : b ≤ (Nat.ceil (max b 0) : ℝ) := le_trans (le_max_left b 0) (Nat.le_ceil _)
    exact le_trans h2 (by exact_mod_cast h1)
  have hev_m : ∀ᶠ n : ℕ in atTop,
      ‖Real.log ((Nat.sqrt n : ℝ) + 1)‖ ≤ (Real.log 2 / 2) * ‖(Nat.sqrt n : ℝ)‖ :=
    hsqrt_tendsto.eventually hbound
  filter_upwards [eventually_ge_atTop 4, hev_m] with n hn hlogm
  set m : ℕ := Nat.sqrt n
  have hm_ge2 : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : m ^ 2 ≤ n)
  have hsqrt_le_2m : Real.sqrt n ≤ 2 * (m : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
    have h1 : (m + 1) * (m + 1) ≤ (2 * m) * (2 * m) := by nlinarith
    have : n ≤ 4 * m ^ 2 := by nlinarith
    have : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log n / 2 := by
    calc
      Real.log (m : ℝ) ≤ Real.log (Real.sqrt n) := Real.log_le_log hm_pos hm_le_sqrt
      _ = Real.log n / 2 := Real.log_sqrt (by positivity)
  have hlogm1_le : Real.log ((m : ℝ) + 1) ≤ (Real.log 2 / 2) * (m : ℝ) := by
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (by positivity)] at hlogm
    exact hlogm
  have hcheb := Chebyshev.pi_ge m
  have hnum : (Real.log 2 / 2) * (m : ℝ) ≤ (m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1) := by
    linarith
  calc
    (Real.log 2 / 2) * Real.sqrt n / Real.log n
        ≤ (Real.log 2 / 2) * (2 * (m : ℝ)) / Real.log n := by gcongr
    _ = ((Real.log 2 / 2) * (m : ℝ)) / (Real.log n / 2) := by ring
    _ ≤ ((Real.log 2 / 2) * (m : ℝ)) / Real.log (m : ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hlogm_pos hlogm_le
    _ ≤ ((m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1)) / Real.log (m : ℝ) := by
          exact div_le_div_of_nonneg_right hnum hlogm_pos.le
    _ ≤ (Nat.primeCounting m : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hcheb

/-- Main proof of `OMA.R_Erdos425_erdos_425_parts_i_R1.H2`. -/
private theorem h2_proof : OMA.R_Erdos425_erdos_425_parts_i_R1.H2 := by
  let A_const : ℝ := Real.log 2 / 16
  have hA_pos : 0 < A_const := by
    dsimp only [A_const]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c : ℝ := (1 / 2) * A_const ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  have hlog_o1 : (fun x : ℝ => (Real.log x) ^ ((3 : ℝ) / 2)) =o[atTop]
      (fun x : ℝ => x ^ ((1 : ℝ) / 4)) :=
    isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 2) (by norm_num)
  have hev_err : ∀ᶠ n : ℕ in atTop,
      ‖(Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)‖ ≤ c * ‖(n : ℝ) ^ ((1 : ℝ) / 4)‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlog_o1.bound hc_pos)
  have hlog_o2 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hev_big : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 16) * ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlog_o2.bound hA_pos)
  filter_upwards [eventually_ge_atTop 4, eventually_primeCounting_sqrt_ge, hev_err, hev_big]
    with n hn hpi_ge herr hbig
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  set m : ℕ := Nat.sqrt n
  have hpi_ge8 : 8 ≤ Nat.primeCounting m := by
    rw [Real.norm_of_nonneg hlogn_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), ← Real.sqrt_eq_rpow] at hbig
    have h8 : (8 : ℝ) ≤ (Real.log 2 / 2) * Real.sqrt n / Real.log n := by
      rw [le_div_iff₀ hlogn_pos]
      linarith
    have h8' : (8 : ℝ) ≤ (Nat.primeCounting m : ℝ) := le_trans h8 hpi_ge
    exact_mod_cast h8'
  obtain ⟨q, hq_prime, h2q, h8q⟩ := exists_prime_sq_between hpi_ge8
  have hcomb_nat := erdos_affine_plane_lower_bound hq_prime h2q
  have hcomb : (q : ℝ) ^ 3 - (Nat.primeCounting m : ℝ) ≤
      (pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ) := by
    have hcast : (Nat.primeCounting n : ℝ) + (q : ℝ) ^ 3 ≤
        (pairProductExtremal n : ℝ) + (Nat.primeCounting m : ℝ) := by
      exact_mod_cast hcomb_nat
    linarith
  set D : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlogn_pos _)
  have hD_eq : (Real.sqrt n / Real.log n) ^ ((3 : ℝ) / 2) = D := by
    dsimp only [D]
    rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hn_pos.le _) hlogn_pos.le,
      ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hlogn_pos.le]
    norm_num
  have hq_sq : A_const * (Real.sqrt n / Real.log n) ≤ (q : ℝ) ^ 2 := by
    have h8qR : (Nat.primeCounting m : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by exact_mod_cast h8q
    have hmul : (Real.log 2 / 2) * Real.sqrt n / Real.log n =
        8 * (A_const * (Real.sqrt n / Real.log n)) := by
      dsimp only [A_const]
      ring
    linarith [hpi_ge]
  have hq_cube : (2 * c) * D ≤ (q : ℝ) ^ 3 := by
    have hpow := Real.rpow_le_rpow
      (mul_nonneg hA_pos.le (div_nonneg (Real.sqrt_nonneg _) hlogn_pos.le))
      hq_sq (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
    rw [Real.mul_rpow hA_pos.le (div_nonneg (Real.sqrt_nonneg _) hlogn_pos.le), hD_eq] at hpow
    have hq_rpow : ((q : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (q : ℝ) ^ 3 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      calc
        ((q : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = ((q : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by norm_cast
        _ = (q : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := (Real.rpow_mul hq0 _ _).symm
        _ = (q : ℝ) ^ (3 : ℝ) := by norm_num
        _ = (q : ℝ) ^ 3 := Real.rpow_natCast (q : ℝ) 3
    rw [hq_rpow] at hpow
    have h2c : 2 * c = A_const ^ ((3 : ℝ) / 2) := by
      dsimp only [c]
      ring
    rwa [h2c]
  have hpi_err : (Nat.primeCounting m : ℝ) ≤ c * D := by
    have hle1 : (Nat.primeCounting m : ℝ) ≤ Real.sqrt n := by
      calc
        (Nat.primeCounting m : ℝ) ≤ (m : ℝ) := by exact_mod_cast primeCounting_le_self m
        _ ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : m ^ 2 ≤ n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogn_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at herr
    have hle2 : Real.sqrt n ≤ c * D := by
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤
          c * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
        have hpos12 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
        have := mul_le_mul_of_nonneg_left herr hpos12
        linarith
      have h34 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      rw [h34] at hmul
      have hlogpow_pos : 0 < (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogn_pos _
      have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          c * (n : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
        (le_div_iff₀ hlogpow_pos).mpr hmul
      rw [Real.sqrt_eq_rpow]
      calc
        (n : ℝ) ^ ((1 : ℝ) / 2)
            ≤ c * (n : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := hdiv
        _ = c * ((n : ℝ) ^ ((3 : ℝ) / 4) * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2))⁻¹) := by ring
        _ = c * D := by
          dsimp only [D]
          rw [← Real.rpow_neg hlogn_pos.le, neg_div]
    exact le_trans hle1 hle2
  rw [le_div_iff₀ hD_pos]
  linarith

end Erdos425H2

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R1.H2 :=
  Erdos425H2.h2_proof
