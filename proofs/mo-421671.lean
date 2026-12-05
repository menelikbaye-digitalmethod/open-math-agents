import OMAStatements.S_mo_421671

namespace OMA.P_mo_421671

open OMA.S_mo_421671

private lemma move_apply {n : ℕ} (f : Fin n → ℚ) (i j : Fin n) (hij : i ≠ j) (x : Fin n) :
    Function.update (Function.update f i ((f i + f j) / 2)) j ((f i + f j) / 2) x =
      f x + (if x = i then (f j - f i) / 2 else 0) + (if x = j then (f i - f j) / 2 else 0) := by
  by_cases hxj : x = j <;> by_cases hxi : x = i <;> simp_all [Function.update] <;> ring

/-- Merge two disjoint equal-size constant blocks into one constant block. -/
lemma merge {n : ℕ} : ∀ (m : ℕ) (A B : Finset (Fin n)), A.card = m → B.card = m →
    Disjoint A B → ∀ (f : Fin n → ℚ) (c₁ c₂ : ℚ), (∀ x ∈ A, f x = c₁) → (∀ x ∈ B, f x = c₂) →
    ∃ g, Relation.ReflTransGen Move f g ∧ (∀ x ∈ A ∪ B, g x = (c₁ + c₂) / 2) ∧
      ∀ x, x ∉ A ∪ B → g x = f x := by
  intro m
  induction m with
  | zero =>
    intro A B hA hB _ f c₁ c₂ _ _
    rw [Finset.card_eq_zero] at hA hB
    subst hA; subst hB
    exact ⟨f, Relation.ReflTransGen.refl, by simp, fun _ _ => rfl⟩
  | succ m ih =>
    intro A B hA hB hAB f c₁ c₂ hfA hfB
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have haB := Finset.disjoint_left.mp hAB ha
    have hbA := Finset.disjoint_left.mp hAB.symm hb
    have hab : a ≠ b := fun e => haB (e ▸ hb)
    let v := (c₁ + c₂) / 2
    let f' := Function.update (Function.update f a v) b v
    have hmove : Move f f' := ⟨a, b, hab, by rw [hfA a ha, hfB b hb]⟩
    have restA : ∀ x ∈ A.erase a, f' x = c₁ := by
      intro x hx
      obtain ⟨hxa, hxA⟩ := Finset.mem_erase.mp hx
      have hxb : x ≠ b := fun e => hbA (e ▸ hxA)
      simp [f', Function.update, hxa, hxb, hfA x hxA]
    have restB : ∀ x ∈ B.erase b, f' x = c₂ := by
      intro x hx
      obtain ⟨hxb, hxB⟩ := Finset.mem_erase.mp hx
      have hxa : x ≠ a := fun e => haB (e ▸ hxB)
      simp [f', Function.update, hxa, hxb, hfB x hxB]
    obtain ⟨g, reach, hin, hout⟩ := ih (A.erase a) (B.erase b)
      (by simp [Finset.card_erase_of_mem ha, hA]) (by simp [Finset.card_erase_of_mem hb, hB])
      (hAB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) f' c₁ c₂ restA restB
    have kept (x : Fin n) : x ∈ A.erase a ∪ B.erase b ↔ x ∈ A ∪ B ∧ x ≠ a ∧ x ≠ b := by
      simp only [Finset.mem_union, Finset.mem_erase]
      grind
    refine ⟨g, .head hmove reach, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxa : x = a
      · subst x
        rw [hout a (by simp [kept])]
        simp [f', Function.update, hab, v]
      · by_cases hxb : x = b
        · subst x
          rw [hout b (by simp [kept])]
          simp [f', v]
        · exact hin x ((kept x).mpr ⟨hx, hxa, hxb⟩)
    · have hxa : x ≠ a := fun e => hx (e ▸ Finset.mem_union_left B ha)
      have hxb : x ≠ b := fun e => hx (e ▸ Finset.mem_union_right A hb)
      rw [hout x (fun h => hx ((kept x).mp h).1)]
      simp [f', Function.update, hxa, hxb]

/-- Any block of size `2^k` can be made constant without touching the other entries. -/
lemma block {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = 2 ^ k → ∀ f : Fin n → ℚ,
    ∃ g c, Relation.ReflTransGen Move f g ∧ (∀ x ∈ S, g x = c) ∧ ∀ x, x ∉ S → g x = f x := by
  intro k
  induction k with
  | zero =>
    intro S hS f
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (by simpa using hS)
    refine ⟨f, f s, Relation.ReflTransGen.refl, ?_, fun _ _ => rfl⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  | succ k ih =>
    intro S hS f
    obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 ^ k)
      (by rw [hS, pow_succ]; omega)
    set B := S \ A with hBdef
    have hB : B.card = 2 ^ k := by
      rw [hBdef, Finset.card_sdiff_of_subset hAS, hS, hA, pow_succ]; omega
    have hAB : Disjoint A B := Finset.disjoint_sdiff
    obtain ⟨g₁, c₁, h₁, h₁in, h₁out⟩ := ih A hA f
    obtain ⟨g₂, c₂, h₂, h₂in, h₂out⟩ := ih B hB g₁
    have h₂A : ∀ x ∈ A, g₂ x = c₁ := by
      intro x hx
      rw [h₂out x (fun h => Finset.disjoint_left.mp hAB hx h), h₁in x hx]
    obtain ⟨g, hg, hgin, hgout⟩ := merge (2 ^ k) A B hA hB hAB g₂ c₁ c₂ h₂A h₂in
    have hU : A ∪ B = S := Finset.union_sdiff_of_subset hAS
    refine ⟨g, (c₁ + c₂) / 2, h₁.trans (h₂.trans hg), ?_, ?_⟩
    · intro x hx; exact hgin x (hU ▸ hx)
    · intro x hx
      have hxA : x ∉ A := fun h => hx (hAS h)
      have hxB : x ∉ B := fun h => hx (Finset.mem_sdiff.mp h).1
      rw [hgout x (hU ▸ hx), h₂out x hxB, h₁out x hxA]

/-- Entries that are integers divided by a power of two. -/
def Dyadic (q : ℚ) : Prop := ∃ e : ℕ, ∃ z : ℤ, (2 : ℚ) ^ e * q = z

lemma dyadic_avg {p q : ℚ} (hp : Dyadic p) (hq : Dyadic q) : Dyadic ((p + q) / 2) := by
  obtain ⟨e₁, z₁, h₁⟩ := hp
  obtain ⟨e₂, z₂, h₂⟩ := hq
  refine ⟨e₁ + e₂ + 1, 2 ^ e₂ * z₁ + 2 ^ e₁ * z₂, ?_⟩
  push_cast
  rw [← h₁, ← h₂]
  ring

lemma invariant {n : ℕ} (f g : Fin n → ℚ) (h : Relation.ReflTransGen Move f g)
    (hf : ∀ i, Dyadic (f i)) : (∀ i, Dyadic (g i)) ∧ ∑ i, g i = ∑ i, f i := by
  induction h with
  | refl => exact ⟨hf, rfl⟩
  | @tail b c _ hmove ih =>
    obtain ⟨ihd, ihs⟩ := ih
    obtain ⟨i, j, hij, rfl⟩ := hmove
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hxj : x = j
      · rw [hxj]; simpa [Function.update] using dyadic_avg (ihd i) (ihd j)
      · by_cases hxi : x = i
        · rw [hxi]; simpa [Function.update, hij] using dyadic_avg (ihd i) (ihd j)
        · simpa [Function.update, hxi, hxj] using ihd x
    · rw [← ihs]
      simp_rw [move_apply b i j hij]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
        Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, if_true]
      ring

theorem solution_main : ∀ n : ℕ, 0 < n → ((∀ f : Fin n → ℚ, Solvable f) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n hn
  constructor
  · intro hall
    set f : Fin n → ℚ := fun i => if i = ⟨0, hn⟩ then 1 else 0 with hfdef
    obtain ⟨g, hg, hconst⟩ := hall f
    have hfd : ∀ i, Dyadic (f i) := by
      intro i
      refine ⟨0, if i = ⟨0, hn⟩ then 1 else 0, ?_⟩
      by_cases h : i = ⟨0, hn⟩ <;> simp [hfdef, h]
    obtain ⟨hgd, hgs⟩ := invariant f g hg hfd
    have hfs : ∑ i, f i = 1 := by simp [hfdef]
    have hsum : (n : ℚ) * g ⟨0, hn⟩ = 1 := by
      rw [← hfs, ← hgs]
      simp_rw [hconst _ ⟨0, hn⟩]; simp
    obtain ⟨e, z, hz⟩ := hgd ⟨0, hn⟩
    have hint : ((n : ℤ) * z : ℚ) = ((2 ^ e : ℕ) : ℤ) := by
      push_cast
      rw [← hz]
      calc (n : ℚ) * (2 ^ e * g ⟨0, hn⟩) = 2 ^ e * ((n : ℚ) * g ⟨0, hn⟩) := by ring
        _ = 2 ^ e := by rw [hsum, mul_one]
    have hint' : (n : ℤ) * z = ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hint
    have hdvd : (n : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := ⟨z, hint'.symm⟩
    have hdvd' : n ∣ 2 ^ e := Int.natCast_dvd_natCast.mp hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd'
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩ f
    obtain ⟨g, c, hg, hgc, _⟩ := block k (Finset.univ : Finset (Fin n))
      (by rw [Finset.card_univ, Fintype.card_fin, hk]) f
    exact ⟨g, hg, fun i j => by rw [hgc i (Finset.mem_univ _), hgc j (Finset.mem_univ _)]⟩

end OMA.P_mo_421671

theorem OMA.solution : type_of% @OMA.S_mo_421671.main := OMA.P_mo_421671.solution_main
