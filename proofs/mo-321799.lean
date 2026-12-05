import OMAStatements.S_mo_321799
import Mathlib.Tactic.ByContra

open Function OMA.S_mo_321799

universe u v

namespace OMA.S_mo_321799

private theorem iterate_update_eq {A : Type u} [DecidableEq A]
    (f : A → A) (x z : A) (n : ℕ) (h : ∀ k < n, (f^[k]) z ≠ x) :
    ((update f x x)^[n]) z = (f^[n]) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (fun k hk => h k (by omega))]
      exact update_of_ne (h n (by omega)) x f

private theorem iterate_update_self {A : Type u} [DecidableEq A]
    (f : A → A) (x : A) (n : ℕ) : ((update f x x)^[n]) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, update_self]

private theorem unary_convergence (A : Type u) [Fintype A] [DecidableEq A]
    (I : Type v) [Fintype I] (d : ℕ) (depth weight : I → ℕ)
    (hw : ∀ i, 0 < weight i) (f : A → A)
    (hmin : ∀ x y, unaryScore d depth weight f ≤ unaryScore d depth weight (update f x y)) :
    ∀ i x, (f^[depth i + d]) x = (f^[depth i]) x := by
  let good (i : I) (x : A) : Prop := (f^[depth i + d]) x = (f^[depth i]) x
  have good_forward (i : I) {x : A} (hx : good i x) (k : ℕ) : good i ((f^[k]) x) := by
    unfold good at hx ⊢
    calc
      (f^[depth i + d]) ((f^[k]) x) = (f^[k]) ((f^[depth i + d]) x) := by
        rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm (depth i + d) k]
      _ = (f^[k]) ((f^[depth i]) x) := by rw [hx]
      _ = (f^[depth i]) ((f^[k]) x) := by
        rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm k (depth i)]
  have no_repair (x : A) (i₀ : I) (hx : ¬ good i₀ x)
      (hkeep : ∀ i z, good i z →
        ((update f x x)^[depth i + d]) z = ((update f x x)^[depth i]) z) : False := by
    let g := update f x x
    have hsub (i : I) :
        (Finset.univ.filter fun z => (g^[depth i + d]) z ≠ (g^[depth i]) z) ⊆
          (Finset.univ.filter fun z => (f^[depth i + d]) z ≠ (f^[depth i]) z) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact fun h => hz (hkeep i z h)
    have hlt : failures (g^[depth i₀ + d]) (g^[depth i₀]) <
        failures (f^[depth i₀ + d]) (f^[depth i₀]) := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub i₀, ?_⟩
      intro h
      have hbad : x ∈ Finset.univ.filter
          (fun z => (f^[depth i₀ + d]) z ≠ (f^[depth i₀]) z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [← h] at hbad
      have hnew := (Finset.mem_filter.mp hbad).2
      exact hnew ((iterate_update_self f x _).trans (iterate_update_self f x _).symm)
    have hdecrease : unaryScore d depth weight g < unaryScore d depth weight f := by
      unfold unaryScore
      refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (Finset.card_le_card (hsub i))) ?_
      exact ⟨i₀, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left hlt (hw i₀)⟩
    exact (not_lt_of_ge (hmin x x)) hdecrease
  intro i₀ z₀
  by_contra hbad
  -- If a state violates every identity, fixing that state preserves every
  -- successful assignment, since successes are forward invariant.
  have hsome (x : A) : ∃ i, good i x := by
    by_contra! hx
    apply no_repair x i₀ (hx i₀)
    intro i z hz
    have hav (k : ℕ) : (f^[k]) z ≠ x := by
      intro he
      exact hx i (he ▸ good_forward i hz k)
    rw [iterate_update_eq f x z _ (fun k _ => hav k),
      iterate_update_eq f x z _ (fun k _ => hav k)]
    exact hz
  -- With a shared exponent difference, every orbit now enters the periodic
  -- part within the same bound. A chain feeding a failing state has a source.
  let B := ∑ i, depth i
  have hperiodic (z : A) : (f^[d]) ((f^[B]) z) = (f^[B]) z := by
    obtain ⟨i, hi⟩ := hsome z
    have hle : depth i ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h := good_forward i hi (B - depth i)
    unfold good at h
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_right_comm (depth i) d,
      Nat.add_sub_of_le hle, Nat.add_comm B d, iterate_add_apply] at h
    exact h
  have hsource : ∃ x : A, (∀ y, f y ≠ x) ∧ ∃ k : ℕ, (f^[k]) x = z₀ := by
    by_contra! h
    have hpre (k : ℕ) : ∃ x : A, (f^[k]) x = z₀ := by
      induction k with
      | zero => exact ⟨z₀, rfl⟩
      | succ k ih =>
          obtain ⟨x, hx⟩ := ih
          have hex : ∃ y, f y = x := by
            by_contra! hNoPre
            exact h x hNoPre k hx
          obtain ⟨y, hy⟩ := hex
          exact ⟨y, by rw [iterate_succ_apply, hy, hx]⟩
    obtain ⟨x, hx⟩ := hpre B
    have hfix : (f^[d]) z₀ = z₀ := hx ▸ hperiodic x
    apply hbad
    change good i₀ z₀
    unfold good
    rw [iterate_add_apply, hfix]
  obtain ⟨x, hx, k, hk⟩ := hsource
  have hbad_x : ¬ good i₀ x := fun h => hbad (hk ▸ good_forward i₀ h k)
  apply no_repair x i₀ hbad_x
  intro i z hz
  by_cases he : z = x
  · subst z
    exact (iterate_update_self f x _).trans (iterate_update_self f x _).symm
  · have hav (l : ℕ) : (f^[l]) z ≠ x := by
      cases l with
      | zero => exact he
      | succ l => rw [iterate_succ_apply']; exact hx _
    rw [iterate_update_eq f x z _ (fun l _ => hav l),
      iterate_update_eq f x z _ (fun l _ => hav l)]
    exact hz

private def semigroupTrap (t : Fin 3 × Fin 3) : Fin 3 :=
  if t.1 = 0 then t.2 else if t.2 = 0 then t.1 else 0

private theorem semigroup_counterexample :
    ∃ m : Fin 3 × Fin 3 → Fin 3,
      0 < assocScore m ∧ ∀ t y, assocScore m ≤ assocScore (update m t y) := by
  exact ⟨semigroupTrap, by decide, by decide⟩

private theorem failures_le {A B : Type u} [Fintype A] [DecidableEq B]
    {f g r : A → B} (h : ∀ x, f x ≠ r x → g x ≠ r x) :
    failures f r ≤ failures g r := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩

private theorem failures_le_add_one {A B : Type u} [Fintype A] [DecidableEq A]
    [DecidableEq B] {f g r : A → B} (a : A)
    (h : ∀ x, f x ≠ r x → x ≠ a → g x ≠ r x) :
    failures f r ≤ failures g r + 1 := by
  calc
    failures f r ≤ (insert a (Finset.univ.filter fun x => g x ≠ r x)).card := by
      apply Finset.card_le_card
      intro x hx
      by_cases he : x = a
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2 he⟩))
    _ ≤ failures g r + 1 := Finset.card_insert_le _ _

private theorem failures_pos {A B : Type u} [Fintype A] [DecidableEq B]
    {f r : A → B} (x : A) (hx : f x ≠ r x) : 0 < failures f r :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

private theorem failures_zero {A B : Type u} [Fintype A] [DecidableEq B]
    {f r : A → B} (h : ∀ x, f x = r x) : failures f r = 0 := by
  simp [failures, h]

private def chainMeet {n : ℕ} (t : Fin n × Fin n) : Fin n := min t.1 t.2

private theorem latticeScore_swap {n : ℕ} (m j : Fin n × Fin n → Fin n) :
    latticeScore m j = latticeScore j m := by
  unfold latticeScore
  ac_rfl

private theorem chain_trap {n : ℕ} (hn : 0 < n)
    (e : Fin n × Fin n) (y : Fin n) (hy : y ≠ chainMeet e) :
    latticeScore (chainMeet (n := n)) chainMeet <
      latticeScore (update chainMeet e y) chainMeet := by
  let m : Fin n × Fin n → Fin n := chainMeet
  let g := update m e y
  let r : Fin n × Fin n → Fin n := Prod.fst
  let l : Fin n × Fin n → Fin n := fun t => min (g t) t.1
  let q : Fin n × Fin n → Fin n := fun t => g (m t, t.1)
  let b := failures m r
  have hm (t : Fin n × Fin n) : min (m t) t.1 = m t :=
    min_eq_left (min_le_left _ _)
  have habs (t : Fin n × Fin n) : m (m t, t.1) = m t := hm t
  have hcomm : failures m (fun t => m t.swap) = 0 :=
    failures_zero (fun t => min_comm t.1 t.2)
  have hidem : failures (fun x => m (x, x)) id = 0 :=
    failures_zero (fun x => min_self x)
  have hassoc : assocScore m = 0 :=
    failures_zero (fun t => min_assoc t.1 t.2.1 t.2.2)
  have hleft₀ : (fun t : Fin n × Fin n => m (m t, t.1)) = m := funext habs
  have hbase : latticeScore m m = n * b + n * b := by
    simp only [latticeScore, Fintype.card_fin, hcomm, hidem, hassoc, hleft₀,
      Nat.mul_zero, Nat.zero_add]
    rfl
  have hnew : n * failures g (fun t => g t.swap) +
      n ^ 2 * failures (fun x => g (x, x)) id +
      n * failures l r + n * failures q r ≤ latticeScore g m := by
    simp only [latticeScore, Fintype.card_fin, hcomm, hidem, hassoc, Nat.mul_zero, Nat.add_zero]
    change _ ≤ n * failures g (fun t => g t.swap) +
      n ^ 2 * failures (fun x => g (x, x)) id +
      assocScore g + n * failures l r + n * failures q r
    omega
  have hlt (t : Fin n × Fin n) (ht : m t ≠ r t) : t.2 < t.1 := by
    by_contra! h
    exact ht (min_eq_left h)
  have hleft (t : Fin n × Fin n) (ht : m t ≠ r t) (hne : t ≠ e) : l t ≠ r t := by
    change min (g t) t.1 ≠ r t
    rw [show g t = m t from update_of_ne hne y m, hm]
    exact ht
  have hright (t : Fin n × Fin n) (ht : m t ≠ r t) (hne : t ≠ e.swap) : q t ≠ r t := by
    have hne' : (m t, t.1) ≠ e := by
      rw [show m t = t.2 from min_eq_right (hlt t ht).le]
      exact fun he => hne (by simpa using congrArg Prod.swap he)
    change g (m t, t.1) ≠ r t
    rw [show g (m t, t.1) = m (m t, t.1) from update_of_ne hne' y m, habs]
    exact ht
  rw [show latticeScore (chainMeet (n := n)) chainMeet = n * b + n * b from hbase]
  change _ < latticeScore g m
  apply lt_of_lt_of_le _ hnew
  by_cases he : e.1 = e.2
  · have he' : e = (e.1, e.1) := Prod.ext rfl he.symm
    have hI : 0 < failures (fun x => g (x, x)) id := by
      apply failures_pos e.1
      change g (e.1, e.1) ≠ e.1
      rw [← he', show g e = y from update_self e y m]
      exact fun h => hy (h.trans (min_eq_left he.le).symm)
    have hL : b ≤ failures l r := failures_le fun t ht => hleft t ht <| by
      intro h
      have hte := hlt t ht
      rw [h] at hte
      exact hte.ne he.symm
    have hR : b ≤ failures q r := failures_le fun t ht => hright t ht <| by
      rintro rfl
      exact (hlt e.swap ht).ne he
    have hI' : 0 < n ^ 2 * failures (fun x => g (x, x)) id :=
      Nat.mul_pos (Nat.pow_pos hn) hI
    have hL' := Nat.mul_le_mul_left n hL
    have hR' := Nat.mul_le_mul_left n hR
    omega
  · have hes : e ≠ e.swap := fun h => he (congrArg Prod.fst h)
    have hC : 2 ≤ failures g (fun t => g t.swap) := by
      have hne : g e ≠ g e.swap := by
        rw [show g e = y from update_self e y m, show g e.swap = m e.swap from
          update_of_ne (Ne.symm hes) y m, show m e.swap = m e from min_comm _ _]
        exact hy
      have hsub : {e, e.swap} ⊆ Finset.univ.filter (fun t => g t ≠ g t.swap) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simp [hne]
        · simpa using hne.symm
      simpa [hes, failures] using Finset.card_le_card hsub
    have hC' := Nat.mul_le_mul_left n hC
    rw [Nat.mul_comm n 2, Nat.two_mul] at hC'
    rcases lt_or_gt_of_ne he with ha | ha
    · have hL : b ≤ failures l r := failures_le fun t ht => hleft t ht <| by
        intro h
        have hte := hlt t ht
        rw [h] at hte
        exact hte.not_gt ha
      have hR : b ≤ failures q r + 1 := failures_le_add_one e.swap hright
      have hL' := Nat.mul_le_mul_left n hL
      have hR' := Nat.mul_le_mul_left n hR
      rw [Nat.mul_add, Nat.mul_one] at hR'
      omega
    · have hL : b ≤ failures l r + 1 := failures_le_add_one e hleft
      have hR : b ≤ failures q r := failures_le fun t ht => hright t ht <| by
        rintro rfl
        exact (hlt e.swap ht).not_gt ha
      have hL' := Nat.mul_le_mul_left n hL
      have hR' := Nat.mul_le_mul_left n hR
      rw [Nat.mul_add, Nat.mul_one] at hL'
      omega

private theorem lattice_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ m j : Fin n × Fin n → Fin n,
      0 < latticeScore m j ∧
      (∀ t y, y ≠ m t → latticeScore m j < latticeScore (update m t y) j) ∧
      (∀ t y, y ≠ j t → latticeScore m j < latticeScore m (update j t y)) := by
  have hn' : 0 < n := by omega
  refine ⟨chainMeet, chainMeet, ?_, chain_trap hn', ?_⟩
  · let x : Fin n := ⟨1, hn⟩
    let z : Fin n := ⟨0, hn'⟩
    have h : 0 < failures (fun t : Fin n × Fin n => chainMeet (chainMeet t, t.1))
        (fun t => t.1) := by
      apply failures_pos (x, z)
      have hzx : z < x := Nat.zero_lt_one
      change min (min x z) x ≠ x
      rw [min_eq_right hzx.le, min_eq_left hzx.le]
      exact hzx.ne
    unfold latticeScore
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.mul_pos hn' h) (Nat.le_add_left _ _)
  · intro t y hy
    rw [latticeScore_swap chainMeet (update chainMeet t y)]
    exact chain_trap hn' t y hy

end OMA.S_mo_321799

theorem OMA.solution : type_of% @OMA.S_mo_321799.main :=
  ⟨unary_convergence, semigroup_counterexample, lattice_counterexample⟩
