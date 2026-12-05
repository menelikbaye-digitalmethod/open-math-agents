import OMAStatements.S_arxiv_2306_04088
-- Credit: @LordMike. Shortened from the proof by @marcusbuffett.
import Mathlib

/-!
Proof of Lemma 3.1 of Curran–Ollis (arXiv:2306.04088). For `p ∈ {2, 3, 5}` the labelings are
the tables given in the paper, checked by `decide`. For `p ≥ 7` start from the labeling with
rows `1, …, p, 3p+1, …, 4p` and `p+1, …, 3p`, swap the labels `1 ↔ 3p` and `4 ↔ 2p`, and when
`p ≡ 2 (mod 3)` also swap `p ↔ 3p`. Every adjacent pair is then either two consecutive integers,
two integers differing by `p` and not divisible by `p`, or one of the few pairs around the
swapped labels, each coprime because `p ≥ 7` is prime.
-/

namespace OMA.Proof_arxiv_2306_04088

open OMA.S_arxiv_2306_04088

theorem c_succ {a b : ℕ} (h : b = a + 1) : Nat.Coprime a b := by
  subst h; simp

theorem c_addp {p a b : ℕ} (hp : p.Prime) (h : b = a + p) (hn : ¬ p ∣ a) : Nat.Coprime a b := by
  subst h
  rw [Nat.coprime_self_add_right, Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 hn

theorem nd {p : ℕ} (hp : p.Prime) (b : ℕ) (h : (0 < b ∧ b < p) ∨ (p < b ∧ b < 2 * p) ∨ (2 * p < b ∧ b < 3 * p) ∨
    (3 * p < b ∧ b < 4 * p) ∨ (4 * p < b ∧ b < 5 * p)) : ¬ p ∣ b := by
  rintro ⟨k, rfl⟩
  have := hp.pos
  rcases k with _ | _ | _ | _ | _ | k <;> rcases h with h | h | h | h | h <;> simp only [mul_zero, mul_add, mul_one] at h <;>
    nlinarith [h]

theorem sm {m b : ℕ} (h : 1 ≤ m ∧ m ≤ 5) (h2 : 2 ∣ m → ¬ 2 ∣ b) (h3 : 3 ∣ m → ¬ 3 ∣ b)
    (h5 : 5 ∣ m → ¬ 5 ∣ b) : Nat.Coprime m b := by
  obtain ⟨h0, h1⟩ := h
  interval_cases m <;> simp_all [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
  exact (Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 (by omega : ¬ 2 ∣ b))).symm

theorem sp {p a b : ℕ} (m : ℕ) (hp : p.Prime) (ha : a = m * p) (hm : Nat.Coprime m b)
    (hpb : ¬ p ∣ b) : Nat.Coprime a b :=
  ha ▸ Nat.Coprime.mul_left hm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)

theorem sp0 {a b : ℕ} (m : ℕ) (ha : a = m) (hm : Nat.Coprime m b) : Nat.Coprime a b := ha ▸ hm

/-- Row-wise description of a labeling of `P₂ × Pₙ`. -/
theorem of_rows (n : ℕ) (g : ℕ → ℕ → ℕ)
    (hinj : ∀ r c r' c', r < 2 → c < n → r' < 2 → c' < n → g r c = g r' c' → r = r' ∧ c = c')
    (hrange : ∀ r c, r < 2 → c < n → 1 ≤ g r c ∧ g r c ≤ 2 * n)
    (hv : ∀ c, c < n → Nat.Coprime (g 0 c) (g 1 c))
    (hh : ∀ r c, r < 2 → c + 1 < n → Nat.Coprime (g r c) (g r (c + 1))) :
    IsPrimeLabeling (ladder n) (fun v => g v.1.val v.2.val) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ r.2 c.2 r'.2 c'.2 h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · rintro ⟨r, c⟩
    have := hrange _ _ r.2 c.2
    simp only [Fintype.card_prod, Fintype.card_fin, Finset.mem_Icc]
    omega
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h
    simp only [ladder, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at h
    rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
    · have hr : r.val = 0 := by omega
      have hr' : r'.val = 1 := by omega
      simp only [hr, hr', h2]; exact hv _ c'.2
    · have hr : r.val = 1 := by omega
      have hr' : r'.val = 0 := by omega
      simp only [hr, hr', h2]; exact (hv _ c'.2).symm
    · simp only [h2, ← h1]; exact hh _ _ r'.2 (by omega)
    · simp only [h2, ← h1]; exact (hh _ _ r'.2 (by omega)).symm

/-- The labeling for `p ≥ 7`: the paper's labeling with `1 ↔ 3p`, `4 ↔ 2p` swapped, and then
`p ↔ 3p` swapped when `p ≡ 2 (mod 3)` (rows and columns indexed from `0`). -/
def row0 (p c : ℕ) : ℕ :=
  if c = 0 then (if p % 3 = 2 then p else 3 * p) else if c = 3 then 2 * p
  else if c + 1 = p then (if p % 3 = 2 then 3 * p else p) else if c < p then c + 1
  else 2 * p + c + 1

def row1 (p c : ℕ) : ℕ :=
  if c + 1 = p then 4 else if c + 1 = 2 * p then 1 else p + c + 1

def gen (p r c : ℕ) : ℕ := if r = 0 then row0 p c else row1 p c

set_option maxHeartbeats 4000000 in
theorem gen_ok (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    IsPrimeLabeling (ladder (2 * p)) (fun v => gen p v.1.val v.2.val) := by
  have hodd : p % 2 = 1 := by
    by_contra hc
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h | h <;> omega
  apply of_rows
  all_goals intros
  all_goals simp only [gen, row0, row1] at *
  all_goals split_ifs at *
  all_goals first | (exfalso; assumption) | omega | skip
  iterate 2 (
    try any_goals first
      | exact c_succ (by omega)
      | exact c_addp hp (by omega) (nd hp _ (by omega))
      | exact sp 1 hp (by omega) (sm (by omega) (by omega) (by omega) (by omega)) (nd hp _ (by omega))
      | exact sp 2 hp (by omega) (sm (by omega) (by omega) (by omega) (by omega)) (nd hp _ (by omega))
      | exact sp 3 hp (by omega) (sm (by omega) (by omega) (by omega) (by omega)) (nd hp _ (by omega))
      | exact sp 4 hp (by omega) (sm (by omega) (by omega) (by omega) (by omega)) (nd hp _ (by omega))
      | exact sp0 1 (by omega) (sm (by omega) (by omega) (by omega) (by omega))
      | exact sp0 2 (by omega) (sm (by omega) (by omega) (by omega) (by omega))
      | exact sp0 3 (by omega) (sm (by omega) (by omega) (by omega) (by omega))
      | exact sp0 4 (by omega) (sm (by omega) (by omega) (by omega) (by omega))
      | exact sp0 5 (by omega) (sm (by omega) (by omega) (by omega) (by omega))
    all_goals apply Nat.Coprime.symm)

/-- The labelings of the paper for `p ∈ {2, 3, 5}`. -/
def tbl : ℕ → List (List ℕ)
  | 2 => [[5, 4, 3, 8], [6, 7, 2, 1]]
  | 3 => [[7, 2, 3, 10, 11, 12], [6, 5, 4, 9, 8, 1]]
  | 5 => [[15, 2, 3, 4, 17, 14, 5, 18, 19, 20], [16, 7, 8, 9, 10, 11, 12, 13, 6, 1]]
  | _ => []

def tg (p r c : ℕ) : ℕ := ((tbl p).getD r []).getD c 0

theorem small_ok (p : ℕ) (hs : p = 2 ∨ p = 3 ∨ p = 5) :
    IsPrimeLabeling (ladder (2 * p)) (fun v => tg p v.1.val v.2.val) := by
  have H1 : ∀ r : Fin 2, ∀ c : Fin (2 * p), ∀ r' : Fin 2, ∀ c' : Fin (2 * p),
      tg p r c = tg p r' c' → (r : ℕ) = r' ∧ (c : ℕ) = c' := by
    rcases hs with rfl | rfl | rfl <;> decide
  have H2 : ∀ r < 2, ∀ c < 2 * p, 1 ≤ tg p r c ∧ tg p r c ≤ 2 * (2 * p) := by
    rcases hs with rfl | rfl | rfl <;> decide
  have H3 : ∀ c < 2 * p, Nat.Coprime (tg p 0 c) (tg p 1 c) := by
    rcases hs with rfl | rfl | rfl <;> decide
  have H4 : ∀ r < 2, ∀ c < 2 * p - 1, Nat.Coprime (tg p r c) (tg p r (c + 1)) := by
    rcases hs with rfl | rfl | rfl <;> decide
  apply of_rows
  · intro r c r' c' hr hc hr' hc' h; exact H1 ⟨r, hr⟩ ⟨c, hc⟩ ⟨r', hr'⟩ ⟨c', hc'⟩ h
  · intro r c hr hc; exact H2 r hr c hc
  · intro c hc; exact H3 c hc
  · intro r c hr hc; exact H4 r hr c (by omega)

theorem main_proof (p : ℕ) (hp : p.Prime) :
    ∃ f : Fin 2 × Fin (2 * p) → ℕ, IsPrimeLabeling (ladder (2 * p)) f ∧
      ∀ j : Fin (2 * p), (j : ℕ) + 1 = 2 * p →
        ({f (0, j), f (1, j)} : Finset ℕ) = {1, 4 * p} := by
  by_cases h7 : 7 ≤ p
  · refine ⟨_, gen_ok p hp h7, ?_⟩
    intro j hj
    have h0 : gen p 0 j = 4 * p := by simp only [gen, row0]; split_ifs <;> omega
    have h1 : gen p 1 j = 1 := by simp only [gen, row1]; split_ifs <;> first | omega | contradiction
    simp only [Fin.val_zero, Fin.val_one, h0, h1]
    exact Finset.pair_comm _ _
  · have hs : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> first | omega | (exfalso; norm_num at hp)
    refine ⟨_, small_ok p hs, ?_⟩
    rintro ⟨j, hjl⟩ hj
    simp only at hj
    rcases hs with rfl | rfl | rfl
    · obtain rfl : j = 3 := by omega
      show ({tg 2 0 3, tg 2 1 3} : Finset ℕ) = {1, 4 * 2}
      decide
    · obtain rfl : j = 5 := by omega
      show ({tg 3 0 5, tg 3 1 5} : Finset ℕ) = {1, 4 * 3}
      decide
    · obtain rfl : j = 9 := by omega
      show ({tg 5 0 9, tg 5 1 9} : Finset ℕ) = {1, 4 * 5}
      decide

end OMA.Proof_arxiv_2306_04088


open OMA.Proof_arxiv_2306_04088 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_04088.main := main_proof
