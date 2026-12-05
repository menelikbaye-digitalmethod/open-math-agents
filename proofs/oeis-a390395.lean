import OMAStatements.S_oeis_a390395

-- Problem: oeis-a390395
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a390395.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter
open OMA.S_oeis_a390395

namespace A390395

def oddMap : ℕ ↪ ℕ where
  toFun i := 2 * i + 1
  inj' := by
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega

def low (k : ℕ) : Finset ℕ := (Finset.range k).map oddMap

def witness (k : ℕ) : Finset ℕ := low k ∪ Finset.Icc (4 * k + 1) (8 * k)

lemma mem_low {k x : ℕ} (hx : x ∈ low k) :
    0 < x ∧ x < 2 * k ∧ x % 2 = 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  have hik := Finset.mem_range.mp hi
  change 0 < 2 * i + 1 ∧ 2 * i + 1 < 2 * k ∧ (2 * i + 1) % 2 = 1
  omega

lemma witness_subset (k : ℕ) : witness k ⊆ Finset.Icc 1 (8 * k) := by
  intro x hx
  apply Finset.mem_Icc.mpr
  rcases Finset.mem_union.mp hx with hl | hr
  · obtain ⟨hpos, hlt, _⟩ := mem_low hl
    omega
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    omega

lemma witness_card (k : ℕ) : (witness k).card = 5 * k := by
  have hd : Disjoint (low k) (Finset.Icc (4 * k + 1) (8 * k)) := by
    apply Finset.disjoint_left.mpr
    intro x hl hr
    have hlt := (mem_low hl).2.1
    have hlo := (Finset.mem_Icc.mp hr).1
    omega
  rw [witness, Finset.card_union_of_disjoint hd, low, Finset.card_map,
    Finset.card_range, Nat.card_Icc]
  omega

lemma even_denominators {a b c : ℕ} (ha : a % 2 = 1)
    (he : b * c = a * (b + c)) : b % 2 = 0 ∧ c % 2 = 0 := by
  have hm : (b % 2 * (c % 2)) % 2 = (1 * ((b % 2 + c % 2) % 2)) % 2 := calc
    _ = (b * c) % 2 := (Nat.mul_mod b c 2).symm
    _ = (a * (b + c)) % 2 := congrArg (fun n => n % 2) he
    _ = _ := by rw [Nat.mul_mod a (b + c) 2, Nat.add_mod b c 2, ha]
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> simp_all

lemma witness_free (k : ℕ) : IsReciprocalFree (witness k) := by
  intro a ha b hb c hc _ _ _ heq
  obtain ⟨ha₁, _⟩ := Finset.mem_Icc.mp (witness_subset k ha)
  obtain ⟨hb₁, hbk⟩ := Finset.mem_Icc.mp (witness_subset k hb)
  obtain ⟨hc₁, hck⟩ := Finset.mem_Icc.mp (witness_subset k hc)
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha₁
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb₁
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc₁
  have hQ : (b : ℚ) * c = (a : ℚ) * (b + c) := by
    field_simp [ne_of_gt haQ, ne_of_gt hbQ, ne_of_gt hcQ] at heq
    linarith only [heq]
  have he : b * c = a * (b + c) := by exact_mod_cast hQ
  have hak : a ≤ 4 * k := by
    by_contra! h
    have hb' : b < 2 * a := by omega
    have hc' : c < 2 * a := by omega
    nlinarith only [he, Nat.mul_lt_mul_of_pos_right hb' hc₁,
      Nat.mul_lt_mul_of_pos_right hc' hb₁]
  have hal : a ∈ low k := by
    rcases Finset.mem_union.mp ha with h | h
    · exact h
    · have := (Finset.mem_Icc.mp h).1
      omega
  obtain ⟨_, hasmall, haodd⟩ := mem_low hal
  obtain ⟨hbe, hce⟩ := even_denominators haodd he
  have large : ∀ x ∈ witness k, x % 2 = 0 → 2 * a < x := by
    intro x hx hxe
    rcases Finset.mem_union.mp hx with hl | hr
    · have := (mem_low hl).2.2
      omega
    · have := (Finset.mem_Icc.mp hr).1
      omega
  nlinarith only [he, Nat.mul_lt_mul_of_pos_right (large b hb hbe) hc₁,
    Nat.mul_lt_mul_of_pos_right (large c hc hce) hb₁]

lemma maximum_lower (k : ℕ) : 5 * k ≤ a (8 * k) := by
  unfold a
  apply le_csSup
  · use 8 * k + 1
    rintro m ⟨S, hsub, _, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · exact ⟨witness k, witness_subset k, witness_free k, witness_card k⟩

end A390395

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390395.main) := by
  intro hlim
  have hsmall : ∀ᶠ n : ℕ in atTop, (a n : ℝ) / (n : ℝ) < 9 / 16 :=
    hlim.eventually (gt_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  let k := N + 1
  have hpos : 0 < ((8 * k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 8 * k by dsimp [k]; omega)
  have hupper := (div_lt_iff₀ hpos).mp (hN (8 * k) (by dsimp [k]; omega))
  have hlower : ((5 * k : ℕ) : ℝ) ≤ (a (8 * k) : ℝ) := by
    exact_mod_cast A390395.maximum_lower k
  push_cast at hpos hupper hlower
  linarith only [hpos, hupper, hlower]
