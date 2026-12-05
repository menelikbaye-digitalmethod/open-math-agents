import FormalConjectures.GreensOpenProblems.«27»

open Filter


lemma sf {p u v : ℕ} (hp : 0 < p) (h : 5 * u / p = 5 * v / p) :
    -(p:ℤ) < 5 * ((u:ℤ) - v) ∧ 5 * ((u:ℤ) - v) < p := by
  have h1 := Nat.div_mul_le_self (5 * u) p
  have h2 := Nat.lt_div_mul_add (a := 5 * u) hp
  have h3 := Nat.div_mul_le_self (5 * v) p
  have h4 := Nat.lt_div_mul_add (a := 5 * v) hp
  rw [h] at h1 h2
  omega

lemma key (p : ℕ) [hp : Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty)
    (hu : HasNoUniqueRepresentation A) : p ≤ 5 ^ A.card := by
  by_contra! hlt
  obtain ⟨l1, l2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (l : ZMod p) (a : A) =>
    (⟨5 * (l * a).val / p, Nat.div_lt_of_lt_mul (by have := (l * a).val_lt; omega)⟩ : Fin 5))
    (by simpa [ZMod.card])
  let g a : ℤ := ((l2 * a).val : ℤ) - (l1 * a).val
  have hg_cast : ∀ a, (g a : ZMod p) = (l2 - l1) * a := fun a => by simp [g]; ring
  have hg_bound : ∀ a ∈ A, -(p:ℤ) < 5 * g a ∧ 5 * g a < p := fun a ha =>
    sf hp.out.pos (Fin.mk.inj (congrFun heq ⟨a, ha⟩)).symm
  have hg_inj : ∀ a ∈ A, ∀ b ∈ A, g a = g b → a = b := fun a _ b _ hab =>
    mul_left_cancel₀ (sub_ne_zero.2 hne.symm) (by rw [← hg_cast, ← hg_cast, hab])
  obtain ⟨a0, ha0, hmax⟩ := A.exists_max_image g hA
  exact Set.eq_empty_iff_forall_notMem.1 hu _ ⟨(a0, a0), ha0, ha0, rfl, fun a1 h1 a2 h2 hs => Or.inl <| by
    have := hg_bound a1 h1
    have := hg_bound a2 h2
    have := hg_bound a0 ha0
    have := Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (g a1 + g a2 - 2 * g a0) p).1
        (by push_cast; linear_combination hg_cast a1 + hg_cast a2 - 2 * hg_cast a0 + (l2 - l1) * hs))
      (abs_lt.2 ⟨by omega, by omega⟩)
    have := hmax a1 h1
    have := hmax a2 h2
    exact ⟨hg_inj a1 h1 a0 ha0 (by omega), hg_inj a2 h2 a0 ha0 (by omega)⟩⟩

lemma univ_nur (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    HasNoUniqueRepresentation (Finset.univ : Finset (ZMod p)) := by
  rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
  rintro n ⟨q, -, -, -, huniq⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({q.1, q.2} : Finset (ZMod p))) (t := Finset.univ)
    (by rw [Finset.card_univ, ZMod.card]; exact Finset.card_le_two.trans_lt (by omega))
  rcases huniq a (by simp) (n - a) (by simp) (by ring) with h | h <;> exact ha (by simp [h.1])

theorem OMA.solution : type_of% @Green27.green_27.variants.previous_lower := by
  refine .of_bound (Real.log 5) ?_
  filter_upwards [inter_mem_inf (mem_atTop 3) (mem_principal_self _)] with p ⟨hp3, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 0 < Real.log 5 := by positivity
  have : Real.log p ≤ Green27.m p * Real.log 5 := by
    refine (div_le_iff₀ h5).1 (le_csInf ⟨p, .univ, by simpa using hp.two_le, univ_nur p hp3, by simp⟩ ?_)
    rintro _ ⟨A, h2, hA, rfl⟩
    rw [div_le_iff₀ h5, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast key p A (Finset.card_pos.1 (by omega)) hA)
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
  nlinarith [Real.le_norm_self (Green27.m p)]
