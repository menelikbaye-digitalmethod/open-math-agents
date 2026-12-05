import OMAReductions.R_Erdos644_erdos_644_parts_i_R1
import Mathlib

/-! A finite obstruction reduction for the seven-edge transversal problem. -/

-- Reduction Erdos644.erdos_644.parts.i.R1.H2.R1 of step Erdos644.erdos_644.parts.i.R1.H2
-- Credit: @SaveEnergy

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1

-- What remains is a finite family containing an edge whose large-overlap neighbors
-- cannot all be met by k/(3m) points.
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

-- A local transversal for each large-overlap neighborhood suffices.
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)) (q d : ℕ),
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∀ a ∈ G, ({e : Finset V | e ∈ G ∧ q < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal d) →
    (G : Set (Finset V)).HasFiniteTransversal (3*(q+d))

-- uses note #479223 (@SantaDemolisher), the lower conjunct of the parent step.
lemma exists_few_misses {N k t : ℕ} (E : Finset (Finset (Fin N)))
    (hunif : ∀ e ∈ E, e.card = k) (h : E.card * (N-k) < N*t) :
    ∃ x : Fin N, (E.filter (fun e => x ∉ e)).card < t := by
  classical
  by_contra! bad
  have bound := Finset.card_nsmul_le_card_nsmul (r := fun (x : Fin N) (e : Finset (Fin N)) => x ∉ e)
    (s := Finset.univ) (t := E) (m := t) (n := N-k)
    (fun x _ => bad x) (by
      intro e he
      have eq : (Finset.univ : Finset (Fin N)).bipartiteBelow (fun x (a : Finset (Fin N)) => x ∉ a) e = eᶜ := by
        ext x
        simp
      rw [eq, Finset.card_compl, Fintype.card_fin, hunif e he]
      exact le_rfl)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

lemma seven_set_lower (m : ℕ) (_hm : 1 ≤ m) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) ∧
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) ∧
      ∀ T : Finset V, (∀ e ∈ F, ∃ x ∈ T, x ∈ e) → 3 * m * k ≤ 4 * m * T.card + 4 * k := by
  classical
  refine ⟨1, ?_⟩
  intro k hk
  let N := k + (3*k-1)/4
  refine ⟨Fin N, {e | e.card = k}, fun _ h => h, ?_, ?_⟩
  · intro E hE h7
    have uniform : ∀ e ∈ E, e.card = k := fun _ he => hE he
    obtain ⟨x, hx⟩ := exists_few_misses (t := 3) E uniform (by
      have := Nat.mul_le_mul_right (N-k) h7
      dsimp [N] at *
      omega)
    let left := E.filter (fun e => x ∉ e)
    have hleft : left.card ≤ 2 := by simpa [left] using Nat.le_of_lt_succ hx
    obtain ⟨y, hy⟩ := exists_few_misses (t := 1) left
      (fun e he => uniform e (Finset.mem_filter.mp he).1) (by
        have := Nat.mul_le_mul_right (N-k) hleft
        dsimp [N] at *
        omega)
    refine ⟨{x,y}, Finset.card_le_two, ?_⟩
    intro e he
    by_cases hxe : x ∈ e
    · exact ⟨x, by simp, hxe⟩
    · refine ⟨y, by simp, ?_⟩
      by_contra hye
      have hmemb : e ∈ left.filter (fun a => y ∉ a) := by simp [left, he, hxe, hye]
      have := Finset.card_pos.mpr ⟨e, hmemb⟩
      omega
  · intro T hits
    have small : Tᶜ.card < k := by
      by_contra! large
      obtain ⟨e, hsub, hcard⟩ := Finset.exists_subset_card_eq large
      obtain ⟨x, hxT, hxe⟩ := hits e hcard
      exact (Finset.mem_compl.mp (hsub hxe)) hxT
    rw [Finset.card_compl, Fintype.card_fin] at small
    have base : 3*k ≤ 4*T.card := by dsimp [N] at small; omega
    nlinarith [Nat.mul_le_mul_left m base]

-- If no b points meet the whole family, a finite subfamily already witnesses it.
private theorem finiteWitness {V : Type} (b : ℕ) (F : Set (Finset V))
    (bad : ¬ F.HasFiniteTransversal b) :
    ∃ G : Finset (Finset V), (G : Set (Finset V)) ⊆ F ∧
      ¬ (G : Set (Finset V)).HasFiniteTransversal b := by
  classical
  have inhabited : F.Nonempty := by
    by_contra! empty
    exact bad ⟨∅, by simp, by simp [empty]⟩
  obtain ⟨a, ha⟩ := inhabited
  induction b generalizing F a with
  | zero =>
    refine ⟨{a}, by simpa, ?_⟩
    rintro ⟨s, hs, cover⟩
    obtain ⟨x, hx, _⟩ := cover a (by simp)
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ b ih =>
    have subBad (x : V) : ¬ ({e ∈ F | x ∉ e} : Set (Finset V)).HasFiniteTransversal b := by
      rintro ⟨s, hs, hit⟩
      refine bad ⟨insert x s, (Finset.card_insert_le x s).trans (by omega), ?_⟩
      intro e he
      by_cases hx : x ∈ e
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, ye⟩ := hit e ⟨he,hx⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, ye⟩
    have witnesses (x : V) : ∃ G : Finset (Finset V),
        (G : Set (Finset V)) ⊆ {e ∈ F | x ∉ e} ∧
        ¬ (G : Set (Finset V)).HasFiniteTransversal b := by
      have ex : ∃ e ∈ F, x ∉ e := by
        by_contra! h
        exact bad ⟨{x}, by simp, fun e he => ⟨x, by simp, h e he⟩⟩
      obtain ⟨e, he, hx⟩ := ex
      exact ih _ (subBad x) e ⟨he,hx⟩
    choose piece inside fails using witnesses
    refine ⟨insert a (a.biUnion piece), ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ha
      · obtain ⟨x, _, hxe⟩ := Finset.mem_biUnion.mp he
        exact (inside x hxe).1
    · rintro ⟨t, ht, cover⟩
      obtain ⟨x, hx, hxa⟩ := cover a (Finset.mem_insert_self _ _)
      refine fails x ⟨t.erase x, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hx]
        omega
      · intro e he
        obtain ⟨y, hy, hye⟩ := cover e (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hxa,he⟩))
        have ne : y ≠ x := fun eq => (inside x he).2 (eq ▸ hye)
        exact ⟨y, Finset.mem_erase.mpr ⟨ne,hy⟩, hye⟩

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1.H2 := by
  classical
  intro hard neighborhoods
  refine ⟨?_, seven_set_lower⟩
  intro m hm
  obtain ⟨K, finiteHard⟩ := hard m hm
  refine ⟨K, ?_⟩
  intro k hk V F uniform seven
  let bound := (3*m+4)*k/(4*m)
  have pos : 0 < 4*m := by omega
  have all : F.HasFiniteTransversal bound := by
    by_contra bad
    obtain ⟨G, sub, obstructs⟩ := finiteWitness bound F bad
    have localSeven (E : Finset (Finset V)) (hEG : E ⊆ G) (small : E.card ≤ 7) :
        (E : Set (Finset V)).HasFiniteTransversal 2 :=
      seven E (fun _ he => sub (hEG he)) small
    by_cases h : ∀ a ∈ G, ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
        Set (Finset V)).HasFiniteTransversal (k/(3*m))
    · obtain ⟨t, ht, meets⟩ := neighborhoods V G (k/4) (k/(3*m)) localSeven h
      refine obstructs ⟨t, (Nat.le_div_iff_mul_le pos).mpr ?_, meets⟩
      have hq := Nat.mul_div_le k 4
      have hd := Nat.mul_div_le k (3*m)
      calc
        t.card * (4*m) ≤ (3*(k/4+k/(3*m))) * (4*m) := Nat.mul_le_mul_right _ ht
        _ = 3*m*(4*(k/4)) + 4*((3*m)*(k/(3*m))) := by ring
        _ ≤ 3*m*k + 4*k := Nat.add_le_add (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left _ hd)
        _ = (3*m+4)*k := by ring
    · push Not at h
      exact obstructs (finiteHard k hk V G (fun e he => uniform e (sub he)) localSeven h)
  obtain ⟨t, ht, meets⟩ := all
  exact ⟨t, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pos).mp ht, meets⟩

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1
