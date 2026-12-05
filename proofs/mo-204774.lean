import OMAStatements.S_mo_204774

open OMA.S_mo_204774

section

variable {A : Type*} [NonUnitalRing A]

private theorem commutatorSum_zero (n : ℕ) : IsCommutatorSum n (0 : A) :=
  ⟨0, 0, by simp [Ring.lie_def]⟩

private theorem commutatorSum_add {m n : ℕ} {x y : A}
    (hx : IsCommutatorSum m x) (hy : IsCommutatorSum n y) :
    IsCommutatorSum (m + n) (x + y) := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨Fin.append a c, Fin.append b d, by simp [Fin.sum_univ_add]⟩

private theorem commutatorSum_mono {m n : ℕ} {x : A} (h : m ≤ n)
    (hx : IsCommutatorSum m x) : IsCommutatorSum n x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [add_zero] using commutatorSum_add hx (commutatorSum_zero r)

variable {𝕜 : Type*} [Field 𝕜] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

private theorem mem_commutatorSubspace_iff {x : A} :
    x ∈ commutatorSubspace 𝕜 A ↔ ∃ n, IsCommutatorSum n x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => ∃ n, IsCommutatorSum n y)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨1, fun _ => a, fun _ => b, by simp⟩
    · exact ⟨0, commutatorSum_zero 0⟩
    · rintro _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, commutatorSum_add hm hn⟩
    · rintro r _ _ ⟨n, a, b, rfl⟩
      refine ⟨n, (fun j => r • a j), b, ?_⟩
      simp only [Ring.lie_def, Finset.smul_sum, smul_sub, smul_mul_assoc, mul_smul_comm]
  · rintro ⟨n, a, b, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(a j, b j), rfl⟩

end

section

variable {𝕜 : Type*} [Field 𝕜] {A : ℕ → Type*}
  [∀ i, NonUnitalRing (A i)] [∀ i, Module 𝕜 (A i)]

private theorem product_commutatorSum_iff {n : ℕ} {x : ∀ i, A i} :
    IsCommutatorSum n x ↔ ∀ i, IsCommutatorSum n (x i) := by
  constructor
  · rintro ⟨a, b, rfl⟩ i
    exact ⟨fun j => a j i, fun j => b j i, Fintype.sum_apply i fun j => ⁅a j, b j⁆⟩
  · intro h
    choose a b hab using h
    refine ⟨fun j i => a i j, fun j i => b i j, funext fun i => ?_⟩
    rw [Fintype.sum_apply]
    exact hab i

private theorem comparison_surjective : Function.Surjective (comparison 𝕜 A) := by
  intro z
  choose x hx using fun i => (commutatorSubspace 𝕜 (A i)).mkQ_surjective (z i)
  exact ⟨(commutatorSubspace 𝕜 (∀ i, A i)).mkQ x, funext hx⟩

private theorem comparison_mkQ_eq_zero_iff (x : ∀ i, A i) :
    comparison 𝕜 A ((commutatorSubspace 𝕜 (∀ i, A i)).mkQ x) = 0 ↔
      ∀ i, x i ∈ commutatorSubspace 𝕜 (A i) := by
  rw [funext_iff]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero _

private theorem comparison_injective_iff :
    Function.Injective (comparison 𝕜 A) ↔
      ∀ x : (∀ i, A i), (∀ i, x i ∈ commutatorSubspace 𝕜 (A i)) →
        x ∈ commutatorSubspace 𝕜 (∀ i, A i) := by
  constructor
  · intro h x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply h
    rw [map_zero]
    exact (comparison_mkQ_eq_zero_iff x).mpr hx
  · intro h
    apply (injective_iff_map_eq_zero (comparison 𝕜 A)).mpr
    intro q hq
    obtain ⟨x, rfl⟩ := (commutatorSubspace 𝕜 (∀ i, A i)).mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x ((comparison_mkQ_eq_zero_iff x).mp hq))

end

theorem OMA.solution : type_of% @OMA.S_mo_204774.main := by
  intro 𝕜 _ A _ _ _ _
  classical
  rw [Function.Bijective, and_iff_left (comparison_surjective (𝕜 := 𝕜) (A := A)),
    comparison_injective_iff]
  constructor
  · intro hinj
    by_contra h
    have hbad : ∀ start width : ℕ, ∃ i, start ≤ i ∧
        ∃ x ∈ commutatorSubspace 𝕜 (A i), ¬ IsCommutatorSum width x := by
      intro start width
      by_contra hno
      apply h
      refine ⟨start, width, fun i hi x hx => ?_⟩
      by_contra hlong
      exact hno ⟨i, hi, x, hx, hlong⟩
    choose index hindex element helement hwidth using hbad
    -- Choose strictly increasing indices so that the witnesses can coexist in one tuple.
    let start : ℕ → ℕ := fun n => Nat.rec 0 (fun width r => index r width + 1) n
    let i (n : ℕ) : ℕ := index (start n) n
    have hi : StrictMono i := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact Nat.lt_of_succ_le (hindex (start (n + 1)) (n + 1))
    have hcoordinates (j : ℕ) : ∃ x : A j, x ∈ commutatorSubspace 𝕜 (A j) ∧
        ∀ n, i n = j → ¬ IsCommutatorSum n x := by
      by_cases hj : ∃ n, i n = j
      · obtain ⟨n, rfl⟩ := hj
        refine ⟨element (start n) n, helement (start n) n, fun m hm => ?_⟩
        rw [hi.injective hm]
        exact hwidth (start n) n
      · exact ⟨0, Submodule.zero_mem _, fun n hn => (hj ⟨n, hn⟩).elim⟩
    choose x hx hlength using hcoordinates
    obtain ⟨n, hn⟩ := (mem_commutatorSubspace_iff (𝕜 := 𝕜)).mp (hinj x hx)
    exact hlength (i n) n rfl ((product_commutatorSum_iff.mp hn) (i n))
  · rintro ⟨cutoff, bound, hbound⟩ x hx
    choose lengths hlength using fun i => (mem_commutatorSubspace_iff (𝕜 := 𝕜)).mp (hx i)
    -- For this tuple, take the maximum of the tail bound and the finitely many prefix lengths.
    let total := max bound ((Finset.range cutoff).sup lengths)
    refine (mem_commutatorSubspace_iff (𝕜 := 𝕜)).mpr
      ⟨total, product_commutatorSum_iff.mpr fun i => ?_⟩
    by_cases hi : cutoff ≤ i
    · exact commutatorSum_mono (le_max_left _ _) (hbound i hi _ (hx i))
    · have hmem : i ∈ Finset.range cutoff := Finset.mem_range.mpr (Nat.lt_of_not_ge hi)
      exact commutatorSum_mono ((Finset.le_sup (f := lengths) hmem).trans (le_max_right _ _))
        (hlength i)
