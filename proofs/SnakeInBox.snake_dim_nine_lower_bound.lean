import FormalConjectures.Wikipedia.SnakeInTheBox

/-! Witness: the first nine-dimensional 191-edge snake of Orland, Fagan et al., A census of new
snake-in-the-box records, arXiv:2607.15270, from Math-AI-Caltech/Snake-in-the-Box,
record_snakes.csv.zip, taken from the incumbent proof. Credit: @Deldor14. Also reused from the
incumbent: coding vertices as naturals through testBit, the kernel-checked certificate that
non-consecutive vertices are distinct and non-adjacent, and the le_csSup step with the bound
IsPath.length_lt.

New here: 190 of its transitions, relabelled, are the base-9 digits of one numeral N, and g is the
running xor of the corresponding powers of two. F (a xor b) is the symmetric difference of F a and
F b (lemma M), so consecutive vertices are adjacent for every n (lemma A) and the walk w is defined
for every length, with explicit vertices (lemma v). For c < 512, if F c has at most one element then
c is zero or a power of two, that is, 512 divides 512 % c; hence a pair check on numerals (lemma K)
gives both injectivity and inducedness. -/

open SimpleGraph SnakeInBox symmDiff Walk
def F (a : ℕ) : Finset (Fin 9) := {i | a.testBit i}

def N := 0x12e8becc331545aaa5b87220eda7dc8952c3cdf2ee99240a86af6e766bc8e6c25b1ac4f654d401f00edc7894bc39a2ae45b8664d81052f8da37da36cf676c02506da285395ae53c9316167

def g : ℕ → ℕ
  | 0 => 0
  | n+1 => g n ^^^ 2 ^ (N / 9 ^ n % 9)

lemma M a b : F (a ^^^ b) = F a ∆ F b := by
  ext
  simp [F, Finset.mem_symmDiff]
  grind

lemma A n : (Hypercube 9).Adj (F (g (n + 1))) (F (g n)) := by
  have := (by decide +kernel : ∀ t : Fin 9, (F (2 ^ t.1)).card = 1) (.ofNat 9 (N / 9 ^ n))
  have := M (g (n + 1)) (g n)
  constructor <;> simp_all [g, Nat.xor_comm (g n)]
  intro
  simp_all

def w : ∀ n, (Hypercube 9).Walk (F (g n)) (F (g 0))
  | 0 => .nil
  | n+1 => .cons (A n) (w n)

lemma v n k : (w n).getVert k = F (g (n - k)) := by
  induction n generalizing k <;> cases k <;> simp_all [w]

lemma K i j (h : i < 191) (k : j < i)
    (e : F (g i) = F (g j) ∨ (Hypercube 9).Adj (F (g i)) (F (g j))) : i = j + 1 := by
  have := (by decide +kernel : ∀ i < 191, ∀ j < i,
    g i ^^^ g j < 512 ∧ (512 ∣ 512 % (g i ^^^ g j) → i = j + 1)) i h j k
  have := (by decide +kernel : ∀ c < 512, (F c).card < 2 → 512 ∣ 512 % c) _ this.1
  rcases e with e | ⟨_, e | e⟩ <;> simp_all [M, symmDiff_comm]

theorem OMA.solution : type_of% @SnakeInBox.snake_dim_nine_lower_bound := by
  have l : (w 190).length = 190 := by decide +kernel
  have q i j := And.intro (K (190 - i) (190 - j)) (A (190 - i)).ne
  refine le_csSup ⟨_, fun _ ⟨_, _, _, _, _, h, _, e⟩ ↦ e ▸ h.length_lt.le⟩
    ⟨_, fun x a y b h ↦ ?_, _, _, w 190,
      (IsPath.getVert_injOn_iff _).1 fun i _ j _ _ ↦ ?_, rfl, l⟩ <;>
    simp only [v, l, mem_verts_toSubgraph, mem_support_iff_exists_getVert,
      toSubgraph_adj_iff, Set.mem_ofPred_eq] at *
  · obtain ⟨i, rfl, _⟩ := a
    obtain ⟨j, rfl, _⟩ := b
    have := q i j
    have := q j i
    obtain rfl | rfl : j = i + 1 ∨ i = j + 1 := by grind [h.symm, h.ne]
    · exact ⟨_, rfl, by omega⟩
    · exact ⟨_, Sym2.eq_swap, by omega⟩
  · have := q i j
    have := q j i
    grind
