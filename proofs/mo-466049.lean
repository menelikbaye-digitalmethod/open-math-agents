import OMAStatements.S_mo_466049

open scoped BigOperators
open OMA.S_mo_466049

private abbrev Vertex := Finset (Fin 3)
private abbrev K := ZMod 2

private def Middle (U : Vertex) : Prop := U.card = 1 ∨ U.card = 2

private instance (U : Vertex) : Decidable (Middle U) :=
  inferInstanceAs (Decidable (U.card = 1 ∨ U.card = 2))

private def middleDim (U : Vertex) : ℕ := if Middle U then 1 else 0

private theorem middle_of_index {U : Vertex} (i : Fin (middleDim U)) : Middle U := by
  by_contra h
  have hi := i.isLt
  simp [middleDim, h] at hi

private theorem middle_index_val {U : Vertex} (i : Fin (middleDim U)) : i.val = 0 := by
  have hi := i.isLt
  simp only [middleDim, if_pos (middle_of_index i)] at hi
  omega

private def coord {U : Vertex} (h : Middle U) : Fin (middleDim U) :=
  ⟨0, by simp [middleDim, h]⟩

private theorem sum_middle {U : Vertex} (h : Middle U) (f : Fin (middleDim U) → K) :
    ∑ j, f j = f (coord h) := by
  apply Finset.sum_eq_single (coord h)
  · intro j _ hne
    exact (hne (Fin.ext (middle_index_val j))).elim
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private def middleModule : CubeModule 3 K where
  dim := middleDim
  arrow := fun _ _ _ _ => 1
  arrow_id U := by
    apply Matrix.ext
    intro i j
    have hij : i = j := Fin.ext ((middle_index_val i).trans (middle_index_val j).symm)
    simp [Matrix.one_apply, hij]
  arrow_comp := by
    intro U V W hUV hVW
    apply Matrix.ext
    intro i j
    have hU := middle_of_index j
    have hW := middle_of_index i
    have hu := Finset.card_le_card hUV
    have hw := Finset.card_le_card hVW
    have hV : Middle V := by
      unfold Middle at *
      omega
    change (∑ l : Fin (middleDim V), (1 : K) * 1) = 1
    simp only [sum_middle hV, mul_one]

private theorem middle_singleton (a : Fin 3) : Middle ({a} : Vertex) := by
  simp [Middle]

private theorem middle_pair (a b : Fin 3) : Middle ({a, b} : Vertex) :=
  Finset.card_pair_eq_one_or_two

private theorem middle_connected (f : Vertex → K)
    (h : ∀ U V, Middle U → Middle V → U ⊆ V → f U = f V) :
    ∀ U, Middle U → f U = f ({0} : Vertex) := by
  intro U hU
  have hpos : 0 < U.card := by
    unfold Middle at hU
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  calc
    f U = f ({a} : Vertex) :=
      (h {a} U (middle_singleton a) hU (Finset.singleton_subset_iff.mpr ha)).symm
    _ = f ({a, 0} : Vertex) :=
      h {a} {a, 0} (middle_singleton a) (middle_pair a 0) (by simp [Finset.singleton_subset_iff])
    _ = f ({0} : Vertex) :=
      (h {0} {a, 0} (middle_singleton 0) (middle_pair a 0) (by simp)).symm

private theorem middle_indecomposable : middleModule.Indecomposable := by
  refine ⟨⟨{0}, (coord (middle_singleton 0)).isLt⟩, ?_⟩
  intro e comm idem
  let f : Vertex → K := fun U =>
    if h : Middle U then e U (coord h) (coord h) else 0
  have hf (U : Vertex) (hU : Middle U) : f U = e U (coord hU) (coord hU) :=
    dif_pos hU
  have hconn : ∀ U, Middle U → f U = f {0} := by
    apply middle_connected
    intro U V hU hV hUV
    have h := congrArg (fun A => A (coord hV) (coord hU)) (comm U V hUV)
    change (∑ l : Fin (middleDim V), e V (coord hV) l * 1) =
      (∑ l : Fin (middleDim U), 1 * e U l (coord hU)) at h
    rw [sum_middle hV, sum_middle hU, mul_one, one_mul] at h
    simpa only [hf U hU, hf V hV] using h.symm
  have hsquare : f {0} * f {0} = f {0} := by
    have h0 := middle_singleton 0
    have hi := congrArg (fun A => A (coord h0) (coord h0)) (idem {0})
    change (∑ l : Fin (middleDim {0}), e {0} (coord h0) l * e {0} l (coord h0)) =
      e {0} (coord h0) (coord h0) at hi
    rw [sum_middle h0] at hi
    simpa only [hf {0} h0] using hi
  have hfactor : f {0} * (f {0} - 1) = 0 := by
    rw [mul_sub, mul_one, hsquare, sub_self]
  have hvalue (U : Vertex) (i j : Fin (middleDim U)) : e U i j = f {0} := by
    have hU := middle_of_index i
    have hi : i = coord hU := Fin.ext (middle_index_val i)
    have hj : j = coord hU := Fin.ext (middle_index_val j)
    rw [hi, hj, ← hf U hU]
    exact hconn U hU
  rcases mul_eq_zero.mp hfactor with hzero | hone
  · left
    intro U
    apply Matrix.ext
    intro i j
    exact (hvalue U i j).trans hzero
  · right
    intro U
    apply Matrix.ext
    intro i j
    have hij : i = j := Fin.ext ((middle_index_val i).trans (middle_index_val j).symm)
    rw [hvalue U i j, sub_eq_zero.mp hone, Matrix.one_apply, if_pos hij]

private theorem neg_one_k : -(1 : K) = 1 := by decide
private theorem two_k : (2 : K) = 0 := by decide

private theorem to_atom (b : Cochain 3 K) (a x y : Fin 3)
    (hxy : x ≠ y) (hset : (Finset.univ : Vertex) \ {a} = {x, y}) :
    toDifferential middleModule Finset.univ b {a} (coord (middle_singleton a)) =
      b {x, a} 0 + b {y, a} 0 := by
  dsimp only [toDifferential, middleModule]
  simp only [neg_one_k, one_pow, one_mul]
  rw [hset, Finset.sum_pair hxy]
  simp only [sum_middle (middle_pair x a), sum_middle (middle_pair y a), coord]

private theorem sum_middle_eq {U V : Vertex} (hUV : U = V) (hV : Middle V) (b : Cochain 3 K) :
    (∑ l : Fin (middleDim U), b U l) = b V 0 := by
  subst hUV
  exact sum_middle hV (fun l => b U l)

private theorem from_pair (b : Cochain 3 K) (a x : Fin 3) (hax : a ≠ x) :
    fromDifferential middleModule ∅ b {a, x} (coord (middle_pair a x)) =
      b {x} 0 + b {a} 0 := by
  have ha : ({a, x} : Vertex).erase a = {x} := by
    simp [hax]
  have hx : ({a, x} : Vertex).erase x = {a} := by
    rw [Finset.pair_comm a x]
    simp [hax.symm]
  dsimp only [fromDifferential, middleModule]
  simp only [Finset.sdiff_empty, neg_one_k, one_pow, one_mul]
  rw [Finset.sum_pair hax]
  exact congrArg₂ (· + ·) (sum_middle_eq ha (middle_singleton x) b)
    (sum_middle_eq hx (middle_singleton a) b)

private theorem even_triangle (a b c : K) : (a + b) + (a + c) + (b + c) = 0 := by
  calc
    _ = (a + a) + (b + b) + (c + c) := by ac_rfl
    _ = 0 := by simp only [← two_mul, two_k, zero_mul]

private theorem ext_to_top : ExtToSimple middleModule (Finset.univ : Vertex) 2 := by
  let z : Cochain 3 K := fun U _ => if U = ({0} : Vertex) then 1 else 0
  refine ⟨z, ?_, ?_⟩
  · intro U hU i
    have hi := middle_of_index i
    have hc := Finset.card_sdiff_add_card_eq_card hU.1
    have hd := hU.2
    have hcard : (Finset.univ : Vertex).card = 3 := by simp
    unfold Middle at hi
    omega
  · rintro ⟨b, hb⟩
    have hdeg : (2 : ℕ) ≠ 0 := by decide
    have h0 : (1 : K) = toDifferential middleModule Finset.univ b {0} (coord (middle_singleton 0)) := by
      simpa only [z, if_pos rfl, if_neg hdeg] using hb {0} (by unfold ToDegree; decide)
        (coord (middle_singleton 0))
    have h1 : (0 : K) = toDifferential middleModule Finset.univ b {1} (coord (middle_singleton 1)) := by
      have hne : ({1} : Vertex) ≠ {0} := by decide
      simpa only [z, if_neg hne, if_neg hdeg] using hb {1} (by unfold ToDegree; decide)
        (coord (middle_singleton 1))
    have h2 : (0 : K) = toDifferential middleModule Finset.univ b {2} (coord (middle_singleton 2)) := by
      have hne : ({2} : Vertex) ≠ {0} := by decide
      simpa only [z, if_neg hne, if_neg hdeg] using hb {2} (by unfold ToDegree; decide)
        (coord (middle_singleton 2))
    rw [to_atom b 0 1 2 (by decide) (by decide),
      Finset.pair_comm (1 : Fin 3) 0, Finset.pair_comm (2 : Fin 3) 0] at h0
    rw [to_atom b 1 0 2 (by decide) (by decide), Finset.pair_comm (2 : Fin 3) 1] at h1
    rw [to_atom b 2 0 1 (by decide) (by decide)] at h2
    have heven := even_triangle (b {0, 1} 0) (b {0, 2} 0) (b {1, 2} 0)
    rw [← h0, ← h1, ← h2] at heven
    exact one_ne_zero (by simpa only [add_zero] using heven)

private theorem ext_from_bottom : ExtFromSimple middleModule (∅ : Vertex) 2 := by
  let z : Cochain 3 K := fun U _ => if U = ({0, 1} : Vertex) then 1 else 0
  refine ⟨z, ?_, ?_⟩
  · intro U hU i
    have hi := middle_of_index i
    have hd : U.card = 3 := by simpa only [Finset.sdiff_empty] using hU.2
    unfold Middle at hi
    omega
  · rintro ⟨b, hb⟩
    have hdeg : (2 : ℕ) ≠ 0 := by decide
    have h01 : (1 : K) = fromDifferential middleModule ∅ b {0, 1} (coord (middle_pair 0 1)) := by
      simpa only [z, if_pos rfl, if_neg hdeg] using hb {0, 1} (by unfold FromDegree; decide)
        (coord (middle_pair 0 1))
    have h02 : (0 : K) = fromDifferential middleModule ∅ b {0, 2} (coord (middle_pair 0 2)) := by
      have hne : ({0, 2} : Vertex) ≠ {0, 1} := by decide
      simpa only [z, if_neg hne, if_neg hdeg] using hb {0, 2} (by unfold FromDegree; decide)
        (coord (middle_pair 0 2))
    have h12 : (0 : K) = fromDifferential middleModule ∅ b {1, 2} (coord (middle_pair 1 2)) := by
      have hne : ({1, 2} : Vertex) ≠ {0, 1} := by decide
      simpa only [z, if_neg hne, if_neg hdeg] using hb {1, 2} (by unfold FromDegree; decide)
        (coord (middle_pair 1 2))
    rw [from_pair b 0 1 (by decide), add_comm] at h01
    rw [from_pair b 0 2 (by decide), add_comm] at h02
    rw [from_pair b 1 2 (by decide), add_comm] at h12
    have heven := even_triangle (b {0} 0) (b {1} 0) (b {2} 0)
    rw [← h01, ← h02, ← h12] at heven
    exact one_ne_zero (by simpa only [add_zero] using heven)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466049.main) := by
  intro h
  have hbad : (2 : ℕ) + 2 ≤ 3 :=
    h 3 K middleModule middle_indecomposable Finset.univ ∅ 2 2 ext_to_top ext_from_bottom
  omega
