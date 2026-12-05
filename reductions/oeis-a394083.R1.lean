import OMAStatements.S_oeis_a394083

namespace OMA.R_oeis_a394083_R1

open OMA.S_oeis_a394083

private theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

private theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

private theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem rotation_no_fixed {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)}
    (hr : IsRotation r) (d : Dart n) : r d ≠ d := by
  intro h
  obtain ⟨equiv, htail⟩ := dart_equiv hn
  let k₀ : Fin (n - 3) := ⟨0, by omega⟩
  let k₁ : Fin (n - 3) := ⟨1, by omega⟩
  have h₀ : r.SameCycle d (equiv (d.val.1, k₀)) := hr.2 _ _ (htail (d.val.1, k₀)).symm
  have h₁ : r.SameCycle d (equiv (d.val.1, k₁)) := hr.2 _ _ (htail (d.val.1, k₁)).symm
  have impossible := equiv.injective ((h₀.eq_of_left h).symm.trans (h₁.eq_of_left h))
  exact Nat.zero_ne_one (congrArg (fun p => p.2.val) impossible)

private theorem face_slots {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)} (hr : IsRotation r) :
    ∃ slots : Quotient (Equiv.Perm.SameCycle.setoid (r * reversal n)) × Fin 3 → Dart n,
      Function.Injective slots ∧
        ((r * reversal n) ^ (3 : ℕ) = 1 → Function.Surjective slots) := by
  let ψ := r * reversal n
  let Q := Quotient (Equiv.Perm.SameCycle.setoid ψ)
  have htail (d : Dart n) : (ψ d).val.1 = d.val.2 := hr.1 (reverseDart d)
  have h₁ (d : Dart n) : ψ d ≠ d := by
    intro h
    exact d.property.1 ((congrArg (fun e : Dart n => e.val.1) h).symm.trans (htail d))
  have h₂ (d : Dart n) : ψ (ψ d) ≠ d := by
    intro h
    have hrev : ψ d = reverseDart d := by
      apply Subtype.ext
      exact Prod.ext (htail d)
        ((htail (ψ d)).symm.trans (congrArg (fun e : Dart n => e.val.1) h))
    exact rotation_no_fixed hn hr (reverseDart d) hrev
  classical
  let slot : Q × Fin 3 → Dart n := fun p => (ψ ^ p.2.val) p.1.out
  have hslot (p : Q × Fin 3) : (Quotient.mk _ (slot p) : Q) = p.1 := by
    refine (Quotient.sound ?_).trans p.1.out_eq
    change ψ.SameCycle ((ψ ^ p.2.val) p.1.out) p.1.out
    rw [Equiv.Perm.sameCycle_pow_left]
  have hslot_inj : Function.Injective slot := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have hq : q = q' := (hslot (q, i)).symm.trans
      ((congrArg (fun e => (Quotient.mk _ e : Q)) h).trans (hslot (q', j)))
    subst q'
    suffices i = j by subst j; rfl
    change (ψ ^ i.val) q.out = (ψ ^ j.val) q.out at h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h₁ _ h).elim
      | exact (h₁ _ h.symm).elim
      | exact (h₂ _ h).elim
      | exact (h₂ _ h.symm).elim
  refine ⟨slot, hslot_inj, ?_⟩
  intro htriangle d
  let q : Q := Quotient.mk _ d
  have hc : ψ.SameCycle q.out d := Quotient.exact q.out_eq
  obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
  refine ⟨(q, ⟨k % 3, Nat.mod_lt _ (by decide)⟩), ?_⟩
  change (ψ ^ (k % 3)) q.out = d
  have hp : ψ ^ k = ψ ^ (k % 3) := by
    calc
      ψ ^ k = ψ ^ (k % 3 + 3 * (k / 3)) := congrArg (ψ ^ ·) (Nat.mod_add_div k 3).symm
      _ = ψ ^ (k % 3) := by rw [pow_add, pow_mul, htriangle, one_pow, mul_one]
  rwa [← hp]

private theorem three_mul_faces_le {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)}
    (hr : IsRotation r) : 3 * faces r ≤ n * (n - 3) := by
  obtain ⟨slots, hslots, _⟩ := face_slots hn hr
  have h := Nat.card_le_card_of_injective slots hslots
  rw [Nat.card_prod, Nat.card_fin, dart_card hn, mul_comm] at h
  exact h

private theorem three_mul_faces_of_triangular {n : ℕ} (hn : 8 ≤ n)
    (r : Equiv.Perm (Dart n)) (hr : IsRotation r)
    (ht : ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d) :
    3 * faces r = n * (n - 3) := by
  obtain ⟨slots, hinj, hsurj⟩ := face_slots hn hr
  have hp : (r * reversal n) ^ (3 : ℕ) = 1 := Equiv.ext ht
  have h := Nat.card_congr (Equiv.ofBijective slots ⟨hinj, hsurj hp⟩)
  rw [Nat.card_prod, Nat.card_fin, dart_card hn, mul_comm] at h
  exact h

private theorem twice_edges {n : ℕ} (hn : 8 ≤ n) :
    2 * (n * (n - 3) / 2) = n * (n - 3) := by
  have hp : (n * (n - 3)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hleft := Nat.mod_lt n (by decide : 0 < 2)
    have hright := Nat.mod_lt (n - 3) (by decide : 0 < 2)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | ho
    · simp [he]
    · have hz : (n - 3) % 2 = 0 := by omega
      simp [hz]
  omega

private theorem euler_genus_lower {n g : ℕ} (hn : 8 ≤ n) (hg : HasEmbeddingGenus n g) :
    (⌈(((n : ℚ)^2 - 9 * n + 12) / 12)⌉ : ℤ).toNat ≤ g := by
  obtain ⟨r, hr, hEuler⟩ := hg
  have hthree : 3 ≤ n := by omega
  have hcast : (↑(n * (n - 3) : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 3) := by
    rw [Nat.cast_mul, Nat.cast_sub hthree]
    norm_num
  have hFaces : (3 : ℚ) * (faces r : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 3) := by
    rw [← hcast]
    exact_mod_cast (show 3 * faces r ≤ n * (n - 3) from three_mul_faces_le hn hr)
  have hEdges : (2 : ℚ) * (↑(n * (n - 3) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 3) := by
    rw [← hcast]
    exact_mod_cast twice_edges hn
  have hEuler' : (2 : ℚ) - 2 * (g : ℚ) =
      (n : ℚ) - (↑(n * (n - 3) / 2 : ℕ) : ℚ) + (faces r : ℚ) := by
    exact_mod_cast hEuler
  apply Int.toNat_le.mpr
  rw [Int.ceil_le]
  push_cast
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
  nlinarith

private theorem euler_bound_of_defect_lt_six {n g : ℕ} (hn : 8 ≤ n)
    (r : Equiv.Perm (Dart n)) (hr : IsRotation r)
    (he : (2 : ℤ) - 2 * (g : ℤ) =
      (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ))
    (hd : n * (n - 3) < 3 * faces r + 6) :
    (⌈(((n : ℚ)^2 - 9 * n + 12) / 12)⌉ : ℤ).toNat = g := by
  have hthree : 3 ≤ n := by omega
  have hcast : (↑(n * (n - 3) : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 3) := by
    rw [Nat.cast_mul, Nat.cast_sub hthree]
    norm_num
  have hEdges : (2 : ℚ) * (↑(n * (n - 3) / 2 : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 3) := by
    rw [← hcast]
    exact_mod_cast twice_edges hn
  have hFaces : (3 : ℚ) * (faces r : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 3) := by
    rw [← hcast]
    exact_mod_cast (show 3 * faces r ≤ n * (n - 3) from three_mul_faces_le hn hr)
  have hDefect : (n : ℚ) * ((n : ℚ) - 3) < 3 * (faces r : ℚ) + 6 := by
    rw [← hcast]
    exact_mod_cast hd
  have hEuler : (2 : ℚ) - 2 * (g : ℚ) =
      (n : ℚ) - (↑(n * (n - 3) / 2 : ℕ) : ℚ) + (faces r : ℚ) := by
    exact_mod_cast he
  have hceil : ⌈(((n : ℚ)^2 - 9 * n + 12) / 12)⌉ = (g : ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
      nlinarith
    · apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
      nlinarith
  rw [hceil, Int.toNat_natCast]

private theorem eulerNumerator_divisible (n : ℕ) (hn : n % 12 = 0 ∨ n % 12 = 9) :
    (12 : ℤ) ∣ ((n : ℤ)^2 - 9 * (n : ℤ) + 12) := by
  let k := n / 12
  have h := Nat.div_add_mod n 12
  rcases hn with h0 | h9
  · have hn : n = 12 * k := by
      change n = 12 * (n / 12)
      omega
    have hz : (n : ℤ) = 12 * (k : ℤ) := by exact_mod_cast hn
    refine ⟨12 * (k : ℤ)^2 - 9 * (k : ℤ) + 1, ?_⟩
    rw [hz]
    ring
  · have hn : n = 12 * k + 9 := by
      change n = 12 * (n / 12) + 9
      omega
    have hz : (n : ℤ) = 12 * (k : ℤ) + 9 := by exact_mod_cast hn
    refine ⟨12 * (k : ℤ)^2 + 9 * (k : ℤ) + 1, ?_⟩
    rw [hz]
    ring

/-- In either triangulatable residue class, constructing a triangular
rotation system is enough to establish the conjectured minimum. -/
private theorem isLeast_of_triangular_rotation {n : ℕ} (hn : 9 ≤ n)
    (hmod : n % 12 = 0 ∨ n % 12 = 9)
    (r : Equiv.Perm (Dart n)) (hr : IsRotation r)
    (ht : ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d) :
    IsLeast {g : ℕ | HasEmbeddingGenus n g}
      (⌈(((n : ℚ)^2 - 9 * n + 12) / 12)⌉ : ℤ).toNat := by
  have hn8 : 8 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn' : (9 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  obtain ⟨t, htVal⟩ := eulerNumerator_divisible n hmod
  have htpos : 0 ≤ t := by
    have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn')]
  let g := t.toNat
  have hg : (g : ℤ) = t := Int.toNat_of_nonneg htpos
  have hcast : (↑(n * (n - 3) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
    rw [Nat.cast_mul, Nat.cast_sub hn3]
    norm_num
  have hF : (3 : ℤ) * (faces r : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
    rw [← hcast]
    exact_mod_cast three_mul_faces_of_triangular hn8 r hr ht
  have hE : (2 : ℤ) * (↑(n * (n - 3) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
    rw [← hcast]
    exact_mod_cast twice_edges hn8
  have hEuler : (2 : ℤ) - 2 * (g : ℤ) =
      (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ) := by
    rw [hg]
    nlinarith
  have hval := euler_bound_of_defect_lt_six hn8 r hr hEuler
    (by rw [three_mul_faces_of_triangular hn8 r hr ht]; omega)
  rw [hval]
  refine ⟨⟨r, hr, hEuler⟩, ?_⟩
  intro y hy
  simpa only [hval] using euler_genus_lower hn8 hy

private theorem conjecture_from_rotations
    (h8 : IsLeast {g : ℕ | HasEmbeddingGenus 8 g} 1)
    (h10 : IsLeast {g : ℕ | HasEmbeddingGenus 10 g} 3)
    (triangular : ∀ n : ℕ, 9 ≤ n → (n % 12 = 0 ∨ n % 12 = 9) →
      ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
        ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d)
    (near : ∀ n : ℕ, 11 ≤ n → n % 12 ≠ 0 → n % 12 ≠ 9 →
      ∃ (r : Equiv.Perm (Dart n)) (g : ℕ), IsRotation r ∧
        (2 : ℤ) - 2 * (g : ℤ) =
          (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ) ∧
        n * (n - 3) < 3 * faces r + 6) :
    ∀ n : ℕ, 8 ≤ n →
      IsLeast {g : ℕ | HasEmbeddingGenus n g}
        (if n = 10 then 3 else
          (⌈(((n : ℚ)^2 - 9 * n + 12) / 12)⌉ : ℤ).toNat) := by
  intro n hn
  by_cases e10 : n = 10
  · subst n
    change IsLeast {g : ℕ | HasEmbeddingGenus 10 g} 3
    exact h10
  rw [if_neg e10]
  by_cases e8 : n = 8
  · subst n
    have val : ⌈((((8 : ℕ) : ℚ)^2 - 9 * ((8 : ℕ) : ℚ) + 12) / 12)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      norm_num
    rw [val]
    exact h8
  by_cases hm : n % 12 = 0 ∨ n % 12 = 9
  · obtain ⟨r, hr, ht⟩ := triangular n (by omega) hm
    exact isLeast_of_triangular_rotation (by omega) hm r hr ht
  · push Not at hm
    have h9 : n ≠ 9 := fun h => hm.2 (h ▸ (by decide : 9 % 12 = 9))
    obtain ⟨r, g, hr, he, hd⟩ := near n (by omega) hm.1 hm.2
    have hval := euler_bound_of_defect_lt_six hn r hr he hd
    rw [hval]
    refine ⟨⟨r, hr, he⟩, ?_⟩
    intro y hy
    simpa only [hval] using euler_genus_lower hn hy

/-- Certify the two small cases used separately by the genus formula.
The ten-vertex case requires excluding a genus-two embedding. -/
def H1 : Prop :=
  HasEmbeddingGenus 8 1 ∧ IsLeast {g : ℕ | HasEmbeddingGenus 10 g} 3

/-- Construct triangular rotation systems in the two eligible residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → (n % 12 = 0 ∨ n % 12 = 9) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
      ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d

/-- Construct rotations with at most five total excess face sides in the
remaining residues. The Euler equation records the resulting genus. -/
def H3 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n % 12 ≠ 0 → n % 12 ≠ 9 →
    ∃ (r : Equiv.Perm (Dart n)) (g : ℕ), IsRotation r ∧
      (2 : ℤ) - 2 * (g : ℤ) =
        (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ) ∧
      n * (n - 3) < 3 * faces r + 6

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394083.main := by
  intro small triangular near
  have eight : IsLeast {g : ℕ | HasEmbeddingGenus 8 g} 1 := by
    refine ⟨small.1, ?_⟩
    intro g hg
    have h := euler_genus_lower (n := 8) (by decide) hg
    have val : ⌈((((8 : ℕ) : ℚ)^2 - 9 * ((8 : ℕ) : ℚ) + 12) / 12)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      norm_num
    rwa [val] at h
  exact conjecture_from_rotations eight small.2 triangular near

end OMA.R_oeis_a394083_R1
