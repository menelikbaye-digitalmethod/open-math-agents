import OMAStatements.S_oeis_a299704
import Mathlib

namespace OMA.R_oeis_a299704_R1

open OMA.S_oeis_a299704

/-- Four-tuple counts exceed every constant multiple of the five-tuple sieve scale. -/
def H1 : Prop := ∀ A : ℕ, ∃ X : ℕ, A * (X / (Nat.log 2 X + 1)^5 + 1) <
    ((Finset.range X).filter fun n =>
      n.Prime ∧ (n+6).Prime ∧ (n+14).Prime ∧ (n+44).Prime).card

/-- Upper bounds for the only five-tuples surviving the local sieve at 2 and 3. -/
def H2 : Prop := ∃ C : ℕ, ∀ X d : ℕ,
    d ∈ ({2,8,12,18,20,24,26,30,32,36,38,42} : Finset ℕ) →
    ((Finset.range X).filter fun n =>
      (n.Prime ∧ (n+6).Prime ∧ (n+14).Prime ∧ (n+44).Prime) ∧ (n+d).Prime).card ≤
      C * (X / (Nat.log 2 X + 1)^5 + 1)

lemma possible_offset {n d : ℕ} (hn : 3<n) (hp : n.Prime) (hp' : (n+14).Prime)
    (h : (n+d).Prime) (lo : 0<d) (hi : d<44) (h6 : d≠6) (h14 : d≠14) :
    d ∈ ({2,8,12,18,20,24,26,30,32,36,38,42} : Finset ℕ) := by
  have odd₁ := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have odd₂ := h.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have three {p : ℕ} (prime : p.Prime) (big : 3<p) : ¬ 3 ∣ p := by
    intro hd
    have := (prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have a := three hp hn
  have b := three hp' (by omega)
  have c := three h (by omega)
  have an : n%3 ≠ 0 := fun e => a (Nat.dvd_of_mod_eq_zero e)
  have bn : (n%3+2)%3 ≠ 0 := by
    simpa [Nat.add_mod n 14] using (fun e => b (Nat.dvd_of_mod_eq_zero e) : (n+14)%3 ≠ 0)
  have cn : (n%3+d%3)%3 ≠ 0 := by
    rw [← Nat.add_mod]
    exact fun e => c (Nat.dvd_of_mod_eq_zero e)
  have rn : n%3=2 := by omega
  rw [rn] at cn
  have rd : d%3≠1 := by rintro eq; simp [eq] at cn
  have ed : d%2=0 := by omega
  clear odd₁ odd₂ a b c an bn cn rn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases d <;> first | decide | contradiction

lemma next_index {i a b : ℕ} (ha : Nat.nth Nat.Prime i = a) (hb : b.Prime)
    (hlt : a<b) (gap : ∀ x, a<x → x<b → ¬ x.Prime) : Nat.nth Nat.Prime (i+1) = b := by
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  rw [ha] at inc
  apply le_antisymm
  · by_contra! hh
    have := Nat.le_nth_of_lt_nth_succ hh hb
    omega
  · by_contra! hh
    exact gap _ inc hh (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)

lemma consecutive {n : ℕ} (hp : n.Prime) (h6 : (n+6).Prime)
    (h14 : (n+14).Prime) (h44 : (n+44).Prime)
    (avoid : ∀ d, 0<d → d<44 → d≠6 → d≠14 → ¬ (n+d).Prime) : T (n+44) := by
  let i := Nat.count Nat.Prime n
  have e₀ : Nat.nth Nat.Prime i = n := Nat.nth_count hp
  have blocked {x : ℕ} (h : n<x) (h' : x<n+44) (u : x≠n+6) (v : x≠n+14) :
      ¬ x.Prime := by
    simpa [Nat.add_sub_of_le (le_of_lt h)] using
      avoid (x-n) (by omega) (by omega) (by omega) (by omega)
  have e₁ := next_index e₀ h6 (by omega) (fun x a b => blocked a (by omega) (by omega) (by omega))
  have e₂ := next_index e₁ h14 (by omega) (fun x a b => blocked (by omega) (by omega) (by omega) (by omega))
  have e₃ := next_index e₂ h44 (by omega) (fun x a b => blocked (by omega) b (by omega) (by omega))
  refine ⟨i+4, by omega, ?_⟩
  simp [pr, e₀, e₁, e₂, e₃, Nat.add_assoc]

lemma sift (Q D : Finset ℕ) (F : ℕ → Finset ℕ) (B C scale : ℕ)
    (pos : 0<scale) (big : (B+D.card*C)*scale < Q.card)
    (bounds : ∀ d ∈ D, (F d).card ≤ C*scale) :
    ∃ n ∈ Q, B ≤ n ∧ ∀ d ∈ D, n ∉ F d := by
  have small : ¬ Q ⊆ Finset.range B ∪ D.biUnion F := by
    intro sub
    have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hcard
    have bound := Finset.card_biUnion_le_card_mul D F _ bounds
    have low := Nat.le_mul_of_pos_right B pos
    rw [Nat.add_mul, Nat.mul_assoc] at big
    omega
  obtain ⟨n, hn, miss⟩ := Finset.not_subset.mp small
  rw [Finset.mem_union, not_or] at miss
  exact ⟨n, hn, (Nat.not_lt.mp fun h => miss.1 (Finset.mem_range.mpr h)),
    fun d hd hf => miss.2 (Finset.mem_biUnion.mpr ⟨d, hd, hf⟩)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a299704.main := by
  rintro plentiful ⟨C, sieve⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  let D : Finset ℕ := {2,8,12,18,20,24,26,30,32,36,38,42}
  obtain ⟨X, hx⟩ := plentiful (B+4+D.card*C)
  let Q := (Finset.range X).filter fun n =>
    n.Prime ∧ (n+6).Prime ∧ (n+14).Prime ∧ (n+44).Prime
  let F := fun d : ℕ => (Finset.range X).filter fun n =>
    (n.Prime ∧ (n+6).Prime ∧ (n+14).Prime ∧ (n+44).Prime) ∧ (n+d).Prime
  obtain ⟨n, hn, hn', missed⟩ := sift Q D F (B+4) C _ (Nat.succ_pos _) hx (sieve X)
  obtain ⟨hX, hp, h6, h14, h44⟩ := Finset.mem_filter.mp hn
  refine ⟨n+44, consecutive hp h6 h14 h44 ?_, by omega⟩
  intro d hd hd' du dv prime
  have hD := possible_offset (by omega) hp h14 prime hd hd' du dv
  exact missed d hD (Finset.mem_filter.mpr ⟨hX, ⟨hp,h6,h14,h44⟩, prime⟩)

end OMA.R_oeis_a299704_R1
