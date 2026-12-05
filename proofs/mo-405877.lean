import OMAStatements.S_mo_405877

namespace OMA.P_mo_405877

abbrev D : Type := DihedralGroup 4

instance : TopologicalSpace D := ⊥

instance : DiscreteTopology D := ⟨rfl⟩

instance : IsTopologicalGroup D where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

def pA : D → Bool
  | DihedralGroup.r _ => true
  | DihedralGroup.sr _ => false

def pB (x : D) : Bool :=
  decide (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
    x = DihedralGroup.sr 2)

lemma pA_mul : ∀ a b : D, pA a = true → pA b = true → pA (a * b) = true := by decide
lemma pA_inv : ∀ a : D, pA a = true → pA a⁻¹ = true := by decide
lemma pA_one : pA 1 = true := by decide
lemma pA_comm : ∀ a b : D, pA a = true → pA b = true → a * b = b * a := by decide
lemma pA_conj : ∀ g a : D, pA a = true → pA (g * a * g⁻¹) = true := by decide
lemma pB_mul : ∀ a b : D, pB a = true → pB b = true → pB (a * b) = true := by decide
lemma pB_inv : ∀ a : D, pB a = true → pB a⁻¹ = true := by decide
lemma pB_one : pB 1 = true := by decide
lemma pB_comm : ∀ a b : D, pB a = true → pB b = true → a * b = b * a := by decide
lemma pB_conj : ∀ g a : D, pB a = true → pB (g * a * g⁻¹) = true := by decide
lemma witness : pA (DihedralGroup.r 1) = true ∧ pB (DihedralGroup.sr 0) = true ∧
    DihedralGroup.r 1 * DihedralGroup.sr 0 ≠ (DihedralGroup.sr 0 : D) * DihedralGroup.r 1 := by
  decide

abbrev G : Type := ℕ → D

def H : Subgroup G where
  carrier := {g | ∀ i, pA (g i) = true}
  mul_mem' ha hb i := pA_mul _ _ (ha i) (hb i)
  one_mem' _ := pA_one
  inv_mem' ha i := pA_inv _ (ha i)

def P (n i : ℕ) (x : D) : Prop := (i < n → x = 1) ∧ (n ≤ i → pB x = true)

def N (n : ℕ) : Subgroup G where
  carrier := {g | ∀ i, P n i (g i)}
  mul_mem' := by
    intro a b ha hb i
    refine ⟨fun h => ?_, fun h => pB_mul _ _ ((ha i).2 h) ((hb i).2 h)⟩
    show a i * b i = 1
    rw [(ha i).1 h, (hb i).1 h, one_mul]
  one_mem' := fun i => ⟨fun _ => rfl, fun _ => pB_one⟩
  inv_mem' := by
    intro a ha i
    refine ⟨fun h => ?_, fun h => pB_inv _ ((ha i).2 h)⟩
    show (a i)⁻¹ = 1
    rw [(ha i).1 h, inv_one]

lemma isClosed_pi (Q : ℕ → D → Prop) : IsClosed {g : G | ∀ i, Q i (g i)} := by
  have : {g : G | ∀ i, Q i (g i)} = ⋂ i, (fun g : G => g i) ⁻¹' {x | Q i x} := by
    ext g; simp
  rw [this]
  exact isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply i)

lemma comm_lcs (K : Subgroup G) (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) :
    K.lowerCentralSeries 1 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact hK y hy x hx

lemma lcs_comm (K : Subgroup G) (h : K.lowerCentralSeries 1 = ⊥) :
    ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
  intro x hx y hy
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    Subgroup.commutator_eq_bot_iff_le_centralizer] at h
  exact (Subgroup.mem_centralizer_iff.1 (h hx) y hy).symm

end OMA.P_mo_405877

open OMA.P_mo_405877 in
theorem OMA.solution : type_of% @OMA.S_mo_405877.main := by
  intro hmain
  have hNcl : ∀ n, IsClosed ((N n : Subgroup G) : Set G) := fun n => isClosed_pi (P n)
  have hNnorm : ∀ n, (N n).Normal := by
    intro n
    refine ⟨fun a ha g i => ⟨fun h => ?_, fun h => pB_conj _ _ ((ha i).2 h)⟩⟩
    show g i * a i * (g i)⁻¹ = 1
    rw [(ha i).1 h, mul_one, mul_inv_cancel]
  have hNcomm : ∀ n, ∀ x ∈ N n, ∀ y ∈ N n, x * y = y * x := by
    intro n x hx y hy
    funext i
    show x i * y i = y i * x i
    by_cases h : i < n
    · rw [(hx i).1 h, (hy i).1 h]
    · exact pB_comm _ _ ((hx i).2 (by omega)) ((hy i).2 (by omega))
  have hinter : ∀ n m, N n ⊓ N m = N (max n m) := by
    intro n m
    ext g
    simp only [Subgroup.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun h => ?_, fun h => (h1 i).2 (by omega)⟩
      rcases le_total n m with hnm | hnm
      · exact (h2 i).1 (by omega)
      · exact (h1 i).1 (by omega)
    · intro h
      refine ⟨fun i => ⟨fun hi => (h i).1 (by omega), fun hi => ?_⟩,
        fun i => ⟨fun hi => (h i).1 (by omega), fun hi => ?_⟩⟩
      · by_cases hm : i < max n m
        · rw [(h i).1 hm]; exact pB_one
        · exact (h i).2 (by omega)
      · by_cases hm : i < max n m
        · rw [(h i).1 hm]; exact pB_one
        · exact (h i).2 (by omega)
  have hbot : (⨅ M ∈ Set.range N, M) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    funext i
    have : g ∈ N (i + 1) := by
      simp only [Subgroup.mem_iInf] at hg
      exact hg _ ⟨i + 1, rfl⟩
    exact (this i).1 (by omega)
  have hHcl : IsClosed ((H : Subgroup G) : Set G) := isClosed_pi (fun _ x => pA x = true)
  have hHnorm : H.Normal := ⟨fun a ha g i => pA_conj _ _ (ha i)⟩
  have hHcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro x hx y hy
    funext i
    exact pA_comm _ _ (hx i) (hy i)
  obtain ⟨M, ⟨n, rfl⟩, hM⟩ := hmain G 1 (Set.range N) H
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨hNcl n, hNnorm n, comm_lcs _ (hNcomm n)⟩)
    (by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨max n m, (hinter n m).symm⟩)
    hbot hHcl hHnorm hHcomm
  obtain ⟨wa, wb, wne⟩ := witness
  let x : G := fun i => if i = n then DihedralGroup.r 1 else 1
  let y : G := fun i => if i = n then DihedralGroup.sr 0 else 1
  have hx : x ∈ H ⊔ N n := Subgroup.mem_sup_left (fun i => by
    by_cases h : i = n
    · simp [x, h, wa]
    · simp [x, h, pA_one])
  have hy : y ∈ H ⊔ N n := Subgroup.mem_sup_right (fun i => by
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · simp [y, show i ≠ n by omega]
    · by_cases h : i = n
      · simp [y, h, wb]
      · simp [y, h, pB_one])
  have hc := congrFun (lcs_comm _ hM x hx y hy) n
  simp [x, y] at hc
  exact absurd hc (by decide)
