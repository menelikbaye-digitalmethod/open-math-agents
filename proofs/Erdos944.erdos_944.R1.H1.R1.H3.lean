import OMAReductions.R_Erdos944_erdos_944_R1_H1_R1

-- Derived from the merged proof of Erdos944.erdos_944.R1.H1.
-- The helper declarations below are the first part of that merged proof (credit: @MrSeizy,
-- adapted from the Lean proof of Erdos Problem 944 by Liam Kruer and Jensen Kohlmeyer),
-- up to its finite robustness criterion; the winding criterion H3 is read off from it.

namespace Erdos944Proof

/-- Allowed differences in a punctured cyclic three-coloring. -/


def maxStep (a b : Fin 3) : Int :=
  if a = b then 3 else if ((b.val : Int) - a.val) % 3 = 1 then 1 else -1

theorem maxStep_cases (a b : Fin 3) :
    maxStep a b = 3 ∨ maxStep a b = 1 ∨ maxStep a b = -1 := by
  unfold maxStep
  split <;> simp_all
  split <;> simp_all

theorem maxStep_eq_three (a : Fin 3) : maxStep a a = 3 := by
  simp [maxStep]

theorem maxStep_of_ne {a b : Fin 3} (h : a ≠ b) :
    maxStep a b = 1 ∨ maxStep a b = -1 := by
  simp only [maxStep, if_neg h]
  split <;> simp

theorem maxStep_mod_three (a b : Fin 3) :
    maxStep a b % 3 = ((b.val : Int) - a.val) % 3 := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a = b
  · subst b
    simp [maxStep]
  · have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    unfold maxStep
    simp only [if_neg hab]
    split <;> omega

theorem maxStep_reverse {a b : Fin 3} (h : a ≠ b) :
    maxStep a b + maxStep b a = 0 := by
  have h₁ := maxStep_of_ne h
  have h₂ := maxStep_of_ne (Ne.symm h)
  have h₃ := maxStep_mod_three a b
  have h₄ := maxStep_mod_three b a
  omega

theorem proper_square_sum_zero {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    maxStep a b + maxStep b c + maxStep c d + maxStep d a = 0 := by
  have h₁ := maxStep_of_ne hab
  have h₂ := maxStep_of_ne hbc
  have h₃ := maxStep_of_ne hcd
  have h₄ := maxStep_of_ne hda
  have m₁ := maxStep_mod_three a b
  have m₂ := maxStep_mod_three b c
  have m₃ := maxStep_mod_three c d
  have m₄ := maxStep_mod_three d a
  omega

theorem four_step_shortcut {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    3 + maxStep a b + maxStep b c + maxStep c d - maxStep a d ≤ 3 := by
  have h₁ := maxStep_of_ne hab
  have h₂ := maxStep_of_ne hbc
  have h₃ := maxStep_of_ne hcd
  have h₄ := maxStep_cases a d
  have m₁ := maxStep_mod_three a b
  have m₂ := maxStep_mod_three b c
  have m₃ := maxStep_mod_three c d
  have m₄ := maxStep_mod_three a d
  omega

/-- A discrete antiderivative, with value zero at the initial vertex. -/
def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => partialSum f n + f n

theorem prefix_add (f g : Nat → Int) (n : Nat) :
    partialSum (fun j => f j + g j) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [partialSum, ih]; omega

theorem prefix_const (a : Int) (n : Nat) :
    partialSum (fun _ => a) n = (n : Int) * a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp [partialSum, ih, Int.add_mul]

theorem prefix_mod_three (c : Nat → Fin 3) (f : Nat → Int)
    (hf : ∀ j, f j % 3 = ((c (j + 1)).val - (c j).val : Int) % 3) (n : Nat) :
    partialSum f n % 3 = ((c n).val - (c 0).val : Int) % 3 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => have hj := hf n; simp only [partialSum]; omega

theorem prefix_mod_two (f : Nat → Int) (hf : ∀ j, f j % 2 = 1) (n : Nat) :
    partialSum f n % 2 = (n : Int) % 2 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => have hj := hf n; simp only [partialSum]; omega

theorem cycle_flux_mod_six (c : Nat → Fin 3) (f : Nat → Int)
    (hf₃ : ∀ j, f j % 3 = ((c (j + 1)).val - (c j).val : Int) % 3)
    (hf₂ : ∀ j, f j % 2 = 1) {n : Nat} (hn : c n = c 0) :
    (partialSum f n - 3 * (n : Int)) % 6 = 0 := by
  have h₃ := prefix_mod_three c f hf₃ n
  have h₂ := prefix_mod_two f hf₂ n
  rw [hn] at h₃
  omega

/-- Sum of `s` consecutive increments starting at `v`. -/
def windowSum (f : Nat → Int) (v s : Nat) : Int :=
  partialSum (fun j => f (v + j)) s

theorem windowSum_succ (f : Nat → Int) (v s : Nat) :
    windowSum f v (s + 1) = windowSum f v s + f (v + s) := rfl

theorem windowSum_shift (f : Nat → Int) (v s : Nat) :
    windowSum f (v + 1) s - windowSum f v s = f (v + s) - f v := by
  induction s with
  | zero => simp [windowSum, partialSum]
  | succ s ih =>
    simp only [windowSum_succ]
    have hv : v + 1 + s = v + (s + 1) := by omega
    rw [hv]
    omega

theorem windowSum_period (f : Nat → Int) {n : Nat}
    (hf : ∀ v, f (v + n) = f v) (s : Nat) :
    windowSum f s n = partialSum f n := by
  induction s with
  | zero => simp [windowSum]
  | succ s ih =>
    have hs := windowSum_shift f s n
    rw [hf s, ih] at hs
    omega

theorem windowSum_flux (f : Nat → Int) {n : Nat}
    (hf : ∀ v, f (v + n) = f v) (s : Nat) :
    partialSum (fun v => windowSum f v s) n = (s : Int) * partialSum f n := by
  induction s with
  | zero => simp [windowSum, partialSum, prefix_const]
  | succ s ih =>
    have heq : (fun v => windowSum f v (s + 1)) =
        (fun v => windowSum f v s + f (v + s)) := by funext v; rfl
    rw [heq, prefix_add, ih]
    have hs : partialSum (fun v => f (v + s)) n = partialSum f n := by
      have hp := windowSum_period f hf s
      simpa only [windowSum, Nat.add_comm] using hp
    rw [hs]
    simp [Int.add_mul]

theorem flat_offset_constant (f e : Nat → Int) {s : Nat}
    (hflat : ∀ v, e (v + 1) - e v = f (v + s) - f v) (v : Nat) :
    e v - windowSum f v s = e 0 - partialSum f s := by
  induction v with
  | zero => simp [windowSum]
  | succ v ih =>
    have h₁ := hflat v
    have h₂ := windowSum_shift f v s
    omega

theorem flat_flux (f e : Nat → Int) {n s : Nat}
    (hf : ∀ v, f (v + n) = f v)
    (hflat : ∀ v, e (v + 1) - e v = f (v + s) - f v) :
    partialSum e n = (s : Int) * partialSum f n + (n : Int) * (e 0 - partialSum f s) := by
  have heq : e = (fun v => windowSum f v s + (e 0 - partialSum f s)) := by
    funext v
    have hv := flat_offset_constant f e hflat v
    omega
  calc
    partialSum e n = partialSum (fun v => windowSum f v s + (e 0 - partialSum f s)) n :=
      congrArg (fun g => partialSum g n) heq
    _ = _ := by rw [prefix_add, prefix_const, windowSum_flux f hf s]

theorem flat_offset_mod_six (c : Nat → Fin 3) (f e : Nat → Int) {s : Nat}
    (hf₃ : ∀ j, f j % 3 = ((c (j + 1)).val - (c j).val : Int) % 3)
    (hf₂ : ∀ j, f j % 2 = 1)
    (he₃ : e 0 % 3 = ((c s).val - (c 0).val : Int) % 3)
    (he₂ : e 0 % 2 = 1) :
    (e 0 - partialSum f s - 3 * (1 - (s : Int))) % 6 = 0 := by
  have h₃ := prefix_mod_three c f hf₃ s
  have h₂ := prefix_mod_two f hf₂ s
  omega

theorem exists_flux_character (c : Nat → Fin 3) (f : Nat → Int) {n : Nat}
    (hcn : c n = c 0) (hperiod : ∀ v, f (v + n) = f v)
    (hf₃ : ∀ j, f j % 3 = ((c (j + 1)).val - (c j).val : Int) % 3)
    (hf₂ : ∀ j, f j % 2 = 1) :
    ∃ K : Int, ∀ (s : Nat) (e : Nat → Int),
      (∀ v, e (v + 1) - e v = f (v + s) - f v) →
      e 0 % 3 = ((c s).val - (c 0).val : Int) % 3 →
      e 0 % 2 = 1 →
      ∃ z : Int, partialSum e n = 3 * (n : Int) + 6 * K * s + 6 * n * z := by
  let K : Int := (partialSum f n - 3 * n) / 6
  have hm := cycle_flux_mod_six c f hf₃ hf₂ hcn
  have hK : partialSum f n = 3 * (n : Int) + 6 * K := by dsimp [K]; omega
  refine ⟨K, fun s e hflat he₃ he₂ => ?_⟩
  let z : Int := (e 0 - partialSum f s - 3 * (1 - (s : Int))) / 6
  have hm' := flat_offset_mod_six c f e hf₃ hf₂ he₃ he₂
  have hz : e 0 - partialSum f s = 3 * (1 - (s : Int)) + 6 * z := by
    dsimp [z]
    omega
  refine ⟨z, ?_⟩
  rw [flat_flux f e hperiod hflat, hK, hz]
  grind

theorem maxStep_mod_two (a b : Fin 3) : maxStep a b % 2 = 1 := by
  have h := maxStep_cases a b
  omega

theorem partialSum_le (f : Nat → Int) (bound : Int) (n : Nat)
    (hf : ∀ j < n, f j ≤ bound) : partialSum f n ≤ (n : Int) * bound := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hp := ih (fun j hj => hf j (by omega))
    have hn := hf n (by omega)
    simp only [partialSum, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem proper_cycle_winding (c : Nat → Fin 3) (t : Nat)
    (hcyc : c (3 * t + 2) = c 0)
    (hproper : ∀ j < 3 * t + 2, c j ≠ c (j + 1)) :
    partialSum (fun j => maxStep (c j) (c (j + 1))) (3 * t + 2) ≤ 3 * (t : Int) := by
  let f := fun j => maxStep (c j) (c (j + 1))
  have hb := partialSum_le f 1 (3 * t + 2) (fun j hj => by
    have h := maxStep_of_ne (hproper j hj)
    dsimp [f]
    omega)
  have hm := cycle_flux_mod_six c f (fun j => maxStep_mod_three _ _)
    (fun j => maxStep_mod_two _ _) hcyc
  dsimp [f] at hb hm
  omega

/-- The increment assigned to an oriented cyclic connection. -/
def directionStep (c : Nat → Fin 3) (s v : Nat) : Int :=
  maxStep (c v) (c (v + s))

theorem directionStep_period (c : Nat → Fin 3) {n : Nat}
    (hc : ∀ v, c (v + n) = c v) (s v : Nat) :
    directionStep c s (v + n) = directionStep c s v := by
  have hi : v + n + s = v + s + n := by omega
  simp only [directionStep, hi, hc]

theorem partialSum_mono (f g : Nat → Int) (n : Nat)
    (h : ∀ v < n, f v ≤ g v) : partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have h₁ := ih (fun v hv => h v (by omega))
    have h₂ := h n (by omega)
    simp only [partialSum]
    omega

/-- Number of monochromatic oriented edges of a fixed connection in one period. -/
def badCount (c : Nat → Fin 3) (s n : Nat) : Int :=
  partialSum (fun v => if c v = c (v + s) then 1 else 0) n

/-- The integral shortfall of a character from the middle third. -/
def characterDeficit (n : Nat) (x : Int) : Int :=
  max 0 ((n : Int) - 3 * min (x % n) ((n : Int) - x % n))

theorem characterDeficit_le_of_flux {n : Nat} (hn : 0 < n) {x z W β : Int}
    (hβ : 0 ≤ β) (hW : W = 3 * (n : Int) + 6 * x + 6 * n * z)
    (hlo : -(n : Int) - 2 * β ≤ W) (hhi : W ≤ (n : Int) + 2 * β) :
    characterDeficit n x ≤ β := by
  let m : Int := x % n
  let q : Int := x / n + z
  have hn' : 0 < (n : Int) := by omega
  have hm₀ : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm₁ : m < n := Int.emod_lt_of_pos _ hn'
  have he := Int.emod_add_mul_ediv x n
  have hW' : W = 3 * (n : Int) + 6 * m + 6 * n * q := by
    dsimp [m, q]
    grind
  have hbounds : (n : Int) - 3 * m ≤ β ∧ (n : Int) - 3 * ((n : Int) - m) ≤ β := by
    by_cases hq₀ : 0 ≤ q
    · have hp := Int.mul_nonneg (show 0 ≤ 6 * (n : Int) by omega) hq₀
      omega
    · by_cases hq₁ : q = -1
      · rw [hq₁] at hW'
        omega
      · have hq₂ : q ≤ -2 := by omega
        have hp := Int.mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ 6 * (n : Int) by omega)
        omega
  have hm : (n : Int) - 3 * min m ((n : Int) - m) ≤ β := by
    rw [Int.min_def]
    split <;> omega
  change max 0 ((n : Int) - 3 * min m ((n : Int) - m)) ≤ β
  rw [Int.max_def]
  split <;> omega

/-- The undirected monochromatic edges of a vertex assignment. -/
def badEdges {V : Type*} (G : SimpleGraph V) {k : Nat} (c : V → Fin k) : Set (Sym2 V) :=
  {e | ∃ v w, e = s(v, w) ∧ G.Adj v w ∧ c v = c w}


theorem badEdges_subset_of_deleted {V : Type*} (G : SimpleGraph V) {k : Nat}
    (edges : Set (Sym2 V)) (c : (G.deleteEdges edges).Coloring (Fin k)) :
    badEdges G c ⊆ edges := by
  rintro e ⟨v, w, rfl, hadj, heq⟩
  by_contra hnot
  exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot⟩) heq



theorem connection_edge_injective {A : Type*} [AddCommGroup A] {a b v w : A}
    (hab : a ≠ -b) (he : s(v, v + a) = s(w, w + b)) : a = b ∧ v = w := by
  rcases Sym2.eq_iff.mp he with ⟨hv, hs⟩ | ⟨hv, hs⟩
  · subst w
    exact ⟨add_left_cancel hs, rfl⟩
  · exfalso
    apply hab
    have hz : b + a = 0 := by
      apply add_left_cancel (a := w)
      simpa only [← add_assoc, ← hv, add_zero] using hs
    exact eq_neg_of_add_eq_zero_right hz

theorem sum_bad_connections_le {A : Type*} [AddCommGroup A] [Fintype A]
    (G : SimpleGraph A) {k : Nat} (c : A → Fin k) (J : Finset A)
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a ≠ -b)
    (hadj : ∀ a ∈ J, ∀ v, G.Adj v (v + a)) :
    ∑ a ∈ J, {v | c v = c (v + a)}.ncard ≤ (badEdges G c).ncard := by
  classical
  let D := Σ a : J, {v : A // c v = c (v + a.val)}
  let f : D → badEdges G c := fun p =>
    ⟨s(p.2.val, p.2.val + p.1.val), p.2.val, p.2.val + p.1.val, rfl,
      hadj p.1.val p.1.property p.2.val, p.2.property⟩
  have hf : Function.Injective f := by
    rintro ⟨a, v⟩ ⟨b, w⟩ h
    have he := congrArg Subtype.val h
    have he' : s(v.val, v.val + a.val) = s(w.val, w.val + b.val) := he
    have hp := connection_edge_injective (hJ a.val a.property b.val b.property) he'
    have hab : a = b := Subtype.ext hp.1
    subst b
    have hvw : v = w := Subtype.ext hp.2
    subst w
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [D, Fintype.card_sigma] at hcard
  simp only [← Nat.card_eq_fintype_card] at hcard
  change (∑ a : J, {v | c v = c (v + a.val)}.ncard) ≤ (badEdges G c).ncard at hcard
  rw [Finset.sum_coe_sort J (fun a => {v | c v = c (v + a)}.ncard)] at hcard
  exact hcard

theorem bad_within_three_of_forward_steps (B : Int → Prop) {n : Nat} (hn : 0 < n)
    (hperiod : Function.Periodic B (n : Int)) (hne : ∃ z, B z)
    (hnext : ∀ z, B z → B (z + 1) ∨ B (z + 2) ∨ B (z + 3)) (v : Int) :
    B v ∨ B (v + 1) ∨ B (v + 2) := by
  by_contra h
  have h₀ : ¬ B v := fun hv => h (Or.inl hv)
  have h₁ : ¬ B (v + 1) := fun hv => h (Or.inr (Or.inl hv))
  have h₂ : ¬ B (v + 2) := fun hv => h (Or.inr (Or.inr hv))
  have hall : ∀ m : Nat, ¬ B (v - m) ∧ ¬ B (v - m + 1) ∧ ¬ B (v - m + 2) := by
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero, sub_zero] using And.intro h₀ (And.intro h₁ h₂)
    | succ m ih =>
      have hi₁ : v - (↑(m + 1) : Int) + 1 = v - m := by omega
      have hi₂ : v - (↑(m + 1) : Int) + 2 = v - m + 1 := by omega
      have hi₃ : v - (↑(m + 1) : Int) + 3 = v - m + 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hv
        have hx := hnext (v - (m + 1 : Nat)) hv
        rw [hi₁, hi₂, hi₃] at hx
        rcases hx with hx | hx | hx
        · exact ih.1 hx
        · exact ih.2.1 hx
        · exact ih.2.2 hx
      · simpa only [hi₁] using ih.1
      · simpa only [hi₂] using ih.2.1
  obtain ⟨z, hz⟩ := hne
  let m : Nat := ((v - z) % n).toNat
  have hn' : (n : Int) ≠ 0 := by omega
  have hm : (m : Int) = (v - z) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
  have hdiv := Int.ediv_mul_add_emod (v - z) n
  have he : v - (m : Int) = z + ((v - z) / n) * n := by omega
  have hp : B (v - m) = B z := by
    rw [he]
    exact hperiod.int_mul ((v - z) / n) z
  exact (hall m).1 (hp.mpr hz)

/-- If fewer than a third of the edges of a cycle are bad and some edge is bad,
then a bad edge is followed by three proper edges. -/
theorem exists_bad_followed_three_good (B : Int → Prop) [DecidablePred B]
    {n : Nat} (hn : 0 < n) (hperiod : Function.Periodic B (n : Int))
    (hne : ∃ z, B z)
    (hcount : 3 * partialSum (fun v : Nat => if B v then 1 else 0) n < (n : Int)) :
    ∃ v : Int, B v ∧ ¬ B (v + 1) ∧ ¬ B (v + 2) ∧ ¬ B (v + 3) := by
  classical
  by_contra hnone
  have hnext : ∀ z, B z → B (z + 1) ∨ B (z + 2) ∨ B (z + 3) := by
    intro z hz
    by_contra h
    exact hnone ⟨z, hz, (fun h₁ => h (Or.inl h₁)),
      (fun h₂ => h (Or.inr (Or.inl h₂))), (fun h₃ => h (Or.inr (Or.inr h₃)))⟩
  let f : Nat → Int := fun v => if B v then 1 else 0
  have hf : ∀ v, f (v + n) = f v := by
    intro v
    simp only [f, Nat.cast_add, hperiod v]
  have hbound : ∀ v < n, 1 ≤ f v + f (v + 1) + f (v + 2) := by
    intro v _
    have hv := bad_within_three_of_forward_steps B hn hperiod hne hnext v
    change 1 ≤ (if B (v : Int) then 1 else 0) +
      (if B ((v : Int) + 1) then 1 else 0) + (if B ((v : Int) + 2) then 1 else 0)
    rcases hv with hv | hv | hv
    all_goals split_ifs <;> first | contradiction | omega
  have hsum := partialSum_mono (fun _ => 1) (fun v => f v + f (v + 1) + f (v + 2)) n hbound
  have hshift (a : Nat) : partialSum (fun v => f (v + a)) n = partialSum f n := by
    simpa only [windowSum, Nat.add_comm] using windowSum_period f hf a
  simp only [prefix_const, Int.mul_one, prefix_add, hshift] at hsum
  change 3 * partialSum f n < (n : Int) at hcount
  omega

/-- The normalized cyclic coordinate used after deleting `v`. -/





theorem partialSum_split (f : Nat → Int) (a b : Nat) :
    partialSum f (a + b) = partialSum f a + windowSum f a b := by
  induction b with
  | zero => simp [windowSum, partialSum]
  | succ b ih =>
    calc
      partialSum f (a + (b + 1)) = partialSum f (a + b) + f (a + b) := rfl
      _ = partialSum f a + windowSum f a b + f (a + b) := by rw [ih]
      _ = partialSum f a + windowSum f a (b + 1) := by rw [windowSum_succ]; omega

/-- Delete indices 1, 2, and 3 while preserving the initial vertex. -/
def skipThree : Nat → Nat
  | 0 => 0
  | j + 1 => j + 4

theorem skipThree_strictMono : StrictMono skipThree := by
  intro i j hij
  cases i <;> cases j <;> simp only [skipThree] <;> omega

theorem skipThree_ne_one (j : Nat) : skipThree j ≠ 1 := by
  cases j <;> simp [skipThree]

theorem skipThree_difference_mod_three {i j : Nat} (hij : i < j) :
    (skipThree j - skipThree i) % 3 = (j - i) % 3 := by
  cases i <;> cases j <;> simp only [skipThree] <;> omega

theorem skipThree_flux (c : Nat → Fin 3) (q : Nat) :
    partialSum (fun j => maxStep (c (skipThree j)) (c (skipThree (j + 1)))) (q + 1) =
      partialSum (fun j => maxStep (c j) (c (j + 1))) (q + 4) -
      partialSum (fun j => maxStep (c j) (c (j + 1))) 4 + maxStep (c 0) (c 4) := by
  let f := fun j => maxStep (c j) (c (j + 1))
  let g := fun j => maxStep (c (skipThree j)) (c (skipThree (j + 1)))
  have hshift : windowSum g 1 q = windowSum f 4 q := by
    unfold windowSum
    congr 1
    funext j
    simp only [g, f, Nat.add_comm 1 j, skipThree]
    apply congrArg₂ maxStep
    · apply congrArg c; omega
    · apply congrArg c; omega
  have h₁ := partialSum_split f 4 q
  have h₂ := partialSum_split g 1 q
  have hstart : partialSum g 1 = maxStep (c 0) (c 4) := by simp [g, partialSum, skipThree]
  rw [hshift, hstart] at h₂
  simp only [Nat.add_comm 4 q, Nat.add_comm 1 q] at h₁ h₂
  change partialSum g (q + 1) = partialSum f (q + 4) - partialSum f 4 + maxStep (c 0) (c 4)
  omega

theorem skipThree_flux_bound (c : Nat → Fin 3) (q : Nat)
    (hbad : c 0 = c 1) (h₁ : c 1 ≠ c 2) (h₂ : c 2 ≠ c 3) (h₃ : c 3 ≠ c 4) :
    partialSum (fun j => maxStep (c j) (c (j + 1))) (q + 4) ≤
      partialSum (fun j => maxStep (c (skipThree j)) (c (skipThree (j + 1)))) (q + 1) + 3 := by
  have hshortcut := four_step_shortcut h₁ h₂ h₃
  have hskip := skipThree_flux c q
  have hstart : partialSum (fun j => maxStep (c j) (c (j + 1))) 4 =
      3 + maxStep (c 1) (c 2) + maxStep (c 2) (c 3) + maxStep (c 3) (c 4) := by
    simp [partialSum, hbad, maxStep_eq_three]
  rw [hstart, hbad] at hskip
  omega

/-- Monochromatic edges of the Andrásfai graph in its linear index order. -/
def badIndexPairs (c : Nat → Fin 3) (n : Nat) : Finset (Nat × Nat) :=
  ((Finset.range n).product (Finset.range n)).filter
    (fun p => p.1 < p.2 ∧ (p.2 - p.1) % 3 = 1 ∧ c p.1 = c p.2)

theorem mem_badIndexPairs (c : Nat → Fin 3) (n i j : Nat) :
    (i, j) ∈ badIndexPairs c n ↔ i < n ∧ j < n ∧ i < j ∧ (j - i) % 3 = 1 ∧ c i = c j := by
  simp [badIndexPairs, and_assoc]

theorem skipThree_badPairs_card (c : Nat → Fin 3) (q : Nat) (hbad : c 0 = c 1) :
    (badIndexPairs (fun j => c (skipThree j)) (q + 1)).card + 1 ≤
      (badIndexPairs c (q + 4)).card := by
  let f : Nat × Nat → Nat × Nat := fun p => (skipThree p.1, skipThree p.2)
  have hf : Function.Injective f := by
    intro p p' h
    exact Prod.ext (skipThree_strictMono.injective (congrArg Prod.fst h))
      (skipThree_strictMono.injective (congrArg Prod.snd h))
  let small := badIndexPairs (fun j => c (skipThree j)) (q + 1)
  have hnot : (0, 1) ∉ small.image f := by
    intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    exact skipThree_ne_one p.2 (congrArg Prod.snd hp)
  have hsub : insert (0, 1) (small.image f) ⊆ badIndexPairs c (q + 4) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (mem_badIndexPairs c (q + 4) 0 1).mpr ⟨by omega, by omega, by omega, by decide, hbad⟩
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi, hj, hij, hmod, hc⟩ := (mem_badIndexPairs _ _ i j).mp hij
      have hbound (a : Nat) (ha : a < q + 1) : skipThree a < q + 4 := by
        cases a <;> simp only [skipThree] <;> omega
      exact (mem_badIndexPairs _ _ _ _).mpr ⟨hbound i hi, hbound j hj,
        skipThree_strictMono hij, (skipThree_difference_mod_three hij).trans hmod, hc⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hf] at hcard
  exact hcard

def cyclicIndex (n v i : Nat) : Nat := (i + v) % n

theorem cyclicIndex_cases {n v i : Nat} (hv : v < n) (hi : i < n) :
    cyclicIndex n v i = i + v ∨ cyclicIndex n v i + n = i + v := by
  by_cases h : i + v < n
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    have hge : n ≤ i + v := by omega
    have hlt : i + v - n < n := by omega
    unfold cyclicIndex
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    omega

theorem cyclicIndex_injective {n v i j : Nat} (hi : i < n) (hj : j < n)
    (h : cyclicIndex n v i = cyclicIndex n v j) : i = j :=
  (Nat.ModEq.add_right_cancel' v h).eq_of_lt_of_lt hi hj

theorem cyclicIndex_preserves_edges {n v i j : Nat} (hn : n % 3 = 2)
    (hv : v < n) (hi : i < n) (hj : j < n) (hij : i < j) (hd : (j - i) % 3 = 1) :
    (cyclicIndex n v i < cyclicIndex n v j ∧
      (cyclicIndex n v j - cyclicIndex n v i) % 3 = 1) ∨
    (cyclicIndex n v j < cyclicIndex n v i ∧
      (cyclicIndex n v i - cyclicIndex n v j) % 3 = 1) := by
  have h₁ := cyclicIndex_cases hv hi
  have h₂ := cyclicIndex_cases hv hj
  have hi' : cyclicIndex n v i < n := Nat.mod_lt _ (by omega)
  have hj' : cyclicIndex n v j < n := Nat.mod_lt _ (by omega)
  have hne : cyclicIndex n v i ≠ cyclicIndex n v j := by
    intro he
    have := cyclicIndex_injective hi hj he
    omega
  by_cases hlt : cyclicIndex n v i < cyclicIndex n v j
  · left
    refine ⟨hlt, ?_⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega
  · right
    refine ⟨by omega, ?_⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

def badIndexEdges (c : Nat → Fin 3) (n : Nat) : Finset (Sym2 Nat) :=
  (badIndexPairs c n).image (fun p => s(p.1, p.2))

theorem card_badIndexEdges (c : Nat → Fin 3) (n : Nat) :
    (badIndexEdges c n).card = (badIndexPairs c n).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' he
  have hlt := ((mem_badIndexPairs c n i j).mp hp).2.2.1
  have hlt' := ((mem_badIndexPairs c n i' j').mp hp').2.2.1
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · omega

/-- Rotating the cyclic color word cannot increase its number of bad Andrásfai edges. -/
theorem rotate_badIndexPairs_le (c : Nat → Fin 3) {n v : Nat}
    (hn : n % 3 = 2) (hv : v < n) :
    (badIndexPairs (fun i => c (cyclicIndex n v i)) n).card ≤ (badIndexPairs c n).card := by
  let rot := cyclicIndex n v
  let small := badIndexEdges (fun i => c (rot i)) n
  have hinj : Set.InjOn (Sym2.map rot) small := by
    intro e he e' he' h
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨i', j'⟩, hp', rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hi, hj, _, _, _⟩ := (mem_badIndexPairs _ _ _ _).mp hp
    obtain ⟨hi', hj', _, _, _⟩ := (mem_badIndexPairs _ _ _ _).mp hp'
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨cyclicIndex_injective hi hi' h₁, cyclicIndex_injective hj hj' h₂⟩
    · exact Or.inr ⟨cyclicIndex_injective hi hj' h₁, cyclicIndex_injective hj hi' h₂⟩
  have hsub : small.image (Sym2.map rot) ⊆ badIndexEdges c n := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hi, hj, hij, hd, hc⟩ := (mem_badIndexPairs _ _ _ _).mp hp
    have hi' : rot i < n := Nat.mod_lt _ (by omega)
    have hj' : rot j < n := Nat.mod_lt _ (by omega)
    rcases cyclicIndex_preserves_edges hn hv hi hj hij hd with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
    · exact Finset.mem_image.mpr ⟨(rot i, rot j),
        (mem_badIndexPairs _ _ _ _).mpr ⟨hi', hj', hlt, hmod, hc⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(rot j, rot i),
        (mem_badIndexPairs _ _ _ _).mpr ⟨hj', hi', hlt, hmod, hc.symm⟩, Sym2.eq_swap⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  simpa only [small, card_badIndexEdges] using hcard

theorem partialSum_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ j < n, f j = g j) : partialSum f n = partialSum g n :=
  le_antisymm (partialSum_mono f g n (fun j hj => (h j hj).le))
    (partialSum_mono g f n (fun j hj => (h j hj).ge))

def periodicColor (c : Nat → Fin 3) (n j : Nat) : Fin 3 := c (j % n)

theorem periodicColor_periodic (c : Nat → Fin 3) (n : Nat) :
    Function.Periodic (periodicColor c n) n := by
  intro j
  simp only [periodicColor, Nat.add_mod_right]

theorem periodicColor_eq {c : Nat → Fin 3} {n j : Nat} (hc : c n = c 0) (hj : j ≤ n) :
    periodicColor c n j = c j := by
  by_cases hlt : j < n
  · simp only [periodicColor, Nat.mod_eq_of_lt hlt]
  · have he : j = n := by omega
    subst j
    simpa only [periodicColor, Nat.mod_self] using hc.symm

theorem periodicColor_flux {c : Nat → Fin 3} {n : Nat} (hc : c n = c 0) :
    partialSum (directionStep (periodicColor c n) 1) n = partialSum (directionStep c 1) n := by
  apply partialSum_congr
  intro j hj
  simp only [directionStep, periodicColor_eq hc (by omega : j ≤ n),
    periodicColor_eq hc (by omega : j + 1 ≤ n)]

theorem rotate_cycle_flux {c : Nat → Fin 3} {n : Nat} (hc : c n = c 0) (v : Nat) :
    partialSum (directionStep (fun j => c (cyclicIndex n v j)) 1) n =
      partialSum (directionStep c 1) n := by
  let p := periodicColor c n
  have hp := periodicColor_periodic c n
  calc
    partialSum (directionStep (fun j => c (cyclicIndex n v j)) 1) n =
        windowSum (directionStep p 1) v n := by
      apply partialSum_congr
      intro j _
      simp only [directionStep, p, periodicColor, cyclicIndex, Nat.add_assoc,
        Nat.add_comm]
    _ = partialSum (directionStep p 1) n :=
      windowSum_period _ (directionStep_period p hp 1) v
    _ = partialSum (directionStep c 1) n := periodicColor_flux hc

theorem partialSum_indicator (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    partialSum (fun j => if P j then 1 else 0) n =
      (((Finset.range n).filter P).card : Int) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hn : n ∉ (Finset.range n).filter P := by simp
    by_cases hp : P n
    · simp [partialSum, ih, Finset.range_add_one, Finset.filter_insert, hp, hn]
    · simp [partialSum, ih, Finset.range_add_one, Finset.filter_insert, hp]

theorem badCycleIndices_le_badIndexPairs (c : Nat → Fin 3) {n : Nat}
    (hn : 3 ≤ n) (hmod : n % 3 = 2) (hc : c n = c 0) :
    ((Finset.range n).filter (fun j => c j = c (j + 1))).card ≤ (badIndexPairs c n).card := by
  let s := (Finset.range n).filter (fun j => c j = c (j + 1))
  let f : Nat → Nat × Nat := fun j => if j + 1 = n then (0, j) else (j, j + 1)
  have hinj : Set.InjOn f s := by
    intro i hi j hj he
    have hi' : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp [f] at he
    split_ifs at he
    all_goals
      have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      dsimp at hfst hsnd
      omega
  have hsub : s.image f ⊆ badIndexPairs c n := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hci⟩ := Finset.mem_filter.mp hi
    have hi' : i < n := Finset.mem_range.mp hi
    by_cases hlast : i + 1 = n
    · have hcol : c 0 = c i := by simpa only [hlast, hc] using hci.symm
      simp only [f, if_pos hlast]
      exact (mem_badIndexPairs c n 0 i).mpr ⟨by omega, hi', by omega, by omega, hcol⟩
    · simp only [f, if_neg hlast]
      exact (mem_badIndexPairs c n i (i + 1)).mpr
        ⟨hi', by omega, by omega, by omega, hci⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  exact hcard

theorem badCount_le_badIndexPairs (c : Nat → Fin 3) {n : Nat}
    (hn : 3 ≤ n) (hmod : n % 3 = 2) (hc : c n = c 0) :
    badCount c 1 n ≤ ((badIndexPairs c n).card : Int) := by
  rw [badCount, partialSum_indicator]
  exact_mod_cast badCycleIndices_le_badIndexPairs c hn hmod hc

def intColor (c : Nat → Fin 3) (n : Nat) (z : Int) : Fin 3 := c ((z % n).toNat)

theorem intColor_nat (c : Nat → Fin 3) {n : Nat} (hc : Function.Periodic c n) (j : Nat) :
    intColor c n j = c j := by
  unfold intColor
  rw [← Int.natCast_emod, Int.toNat_natCast]
  exact hc.map_mod_nat j

theorem intColor_periodic (c : Nat → Fin 3) (n : Nat) :
    Function.Periodic (intColor c n) (n : Int) := by
  intro z
  simp only [intColor, Int.add_emod_right]

theorem int_periodic_emod {α : Type*} {f : Int → α} {n : Int}
    (hf : Function.Periodic f n) (x : Int) : f (x % n) = f x := by
  calc
    f (x % n) = f (x % n + (x / n) * n) := (hf.int_mul (x / n) (x % n)).symm
    _ = f x := congrArg f (by have h := Int.ediv_mul_add_emod x n; omega)

theorem exists_cycle_shortcut_window (c : Nat → Fin 3) {n : Nat} (hn : 0 < n)
    (hc : Function.Periodic c n) (hne : ∃ j < n, c j = c (j + 1))
    (hcount : 3 * badCount c 1 n < (n : Int)) :
    ∃ v < n, c v = c (v + 1) ∧ c (v + 1) ≠ c (v + 2) ∧
      c (v + 2) ≠ c (v + 3) ∧ c (v + 3) ≠ c (v + 4) := by
  classical
  let C := intColor c n
  let B : Int → Prop := fun z => C z = C (z + 1)
  have hpC : Function.Periodic C (n : Int) := intColor_periodic c n
  have hpB : Function.Periodic B (n : Int) := by
    intro z
    change (C (z + n) = C (z + n + 1)) = (C z = C (z + 1))
    have hi : z + (n : Int) + 1 = z + 1 + n := by omega
    rw [hi, hpC z, hpC (z + 1)]
  have hBNat (j : Nat) : B j ↔ c j = c (j + 1) := by
    change intColor c n j = intColor c n ((j : Int) + 1) ↔ c j = c (j + 1)
    rw [intColor_nat c hc j]
    have hj : (j : Int) + 1 = ((j + 1 : Nat) : Int) := by omega
    rw [hj, intColor_nat c hc (j + 1)]
  have hsum : partialSum (fun j : Nat => if B j then 1 else 0) n = badCount c 1 n := by
    apply partialSum_congr
    intro j _
    simp only [hBNat j]
  have hex : ∃ z, B z := by
    obtain ⟨j, _, hj⟩ := hne
    exact ⟨j, (hBNat j).mpr hj⟩
  obtain ⟨z, hz, hz₁, hz₂, hz₃⟩ := exists_bad_followed_three_good B hn hpB hex (by rwa [hsum])
  let v : Nat := (z % n).toNat
  have hn' : (n : Int) ≠ 0 := by omega
  have hv : (v : Int) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
  have hvlt : v < n := by have h := Int.emod_lt_of_pos z (show 0 < (n : Int) by omega); omega
  have htrans (j : Int) : B ((v : Int) + j) = B (z + j) := by
    calc
      B ((v : Int) + j) = B (((v : Int) + j) % n) := (int_periodic_emod hpB _).symm
      _ = B ((z + j) % n) := congrArg B (by rw [hv, Int.emod_add_emod])
      _ = B (z + j) := int_periodic_emod hpB _
  have hP (j : Nat) : (c (v + j) = c (v + j + 1)) ↔ B (z + j) := by
    rw [← hBNat (v + j)]
    apply Iff.of_eq
    simpa only [Nat.cast_add] using htrans j
  refine ⟨v, hvlt, ?_, ?_, ?_, ?_⟩
  · simpa using (hP 0).mpr (by simpa using hz)
  · simpa [Nat.add_assoc] using mt (hP 1).mp hz₁
  · simpa [Nat.add_assoc] using mt (hP 2).mp hz₂
  · simpa [Nat.add_assoc] using mt (hP 3).mp hz₃

theorem badIndexPairs_periodicColor (c : Nat → Fin 3) (n : Nat) :
    badIndexPairs (periodicColor c n) n = badIndexPairs c n := by
  ext ⟨i, j⟩
  rw [mem_badIndexPairs, mem_badIndexPairs]
  constructor <;> rintro ⟨hi, hj, hij, hd, hcol⟩
  all_goals
    refine ⟨hi, hj, hij, hd, ?_⟩
    simpa only [periodicColor, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hcol

/-- The full cyclic winding bound for an Andrásfai graph with at most `t` bad edges. -/
theorem andrasfai_cycle_flux_le (t : Nat) (c : Nat → Fin 3)
    (hcyc : c (3 * t + 2) = c 0) (hbad : (badIndexPairs c (3 * t + 2)).card ≤ t) :
    partialSum (directionStep c 1) (3 * t + 2) ≤ 3 * (t : Int) := by
  induction t generalizing c with
  | zero =>
    have h₀₁ : c 0 ≠ c 1 := by
      intro he
      have hmem : (0, 1) ∈ badIndexPairs c 2 :=
        (mem_badIndexPairs c 2 0 1).mpr ⟨by omega, by omega, by omega, by decide, he⟩
      have hpos := Finset.card_pos.mpr ⟨(0, 1), hmem⟩
      change (badIndexPairs c 2).card ≤ 0 at hbad
      omega
    apply proper_cycle_winding c 0 hcyc
    intro j hj
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl
    · exact h₀₁
    · simpa only [show c 2 = c 0 from hcyc] using h₀₁.symm
  | succ t ih =>
    let n : Nat := 3 * (t + 1) + 2
    let p := periodicColor c n
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hnmod : n % 3 = 2 := by dsimp [n]; omega
    have hp : Function.Periodic p n := periodicColor_periodic c n
    have hpb : (badIndexPairs p n).card ≤ t + 1 := by
      dsimp [p]
      rw [badIndexPairs_periodicColor]
      exact hbad
    have hfluxp : partialSum (directionStep p 1) n = partialSum (directionStep c 1) n :=
      periodicColor_flux hcyc
    change partialSum (directionStep c 1) n ≤ 3 * ((t + 1 : Nat) : Int)
    by_cases hproper : ∀ j < n, p j ≠ p (j + 1)
    · rw [← hfluxp]
      exact proper_cycle_winding p (t + 1) hp.eq hproper
    · push Not at hproper
      have hcycleBad := badCount_le_badIndexPairs p hn hnmod hp.eq
      have hpb' : ((badIndexPairs p n).card : Int) ≤ (t : Int) + 1 := by exact_mod_cast hpb
      have hcount : 3 * badCount p 1 n < (n : Int) := by
        have hnval : (n : Int) = 3 * (t : Int) + 5 := by dsimp [n]; omega
        omega
      obtain ⟨v, hv, hv₀, hv₁, hv₂, hv₃⟩ :=
        exists_cycle_shortcut_window p (by omega) hp hproper hcount
      let d : Nat → Fin 3 := fun j => p (v + j)
      have hd : Function.Periodic d n := hp.const_add v
      have hrot : (fun j => p (cyclicIndex n v j)) = d := by
        funext j
        simpa only [cyclicIndex, d, Nat.add_comm] using hp.map_mod_nat (j + v)
      have hdb : (badIndexPairs d n).card ≤ t + 1 := by
        have h := rotate_badIndexPairs_le p hnmod hv
        rw [hrot] at h
        exact h.trans hpb
      have hfluxd : partialSum (directionStep d 1) n = partialSum (directionStep p 1) n := by
        have h := rotate_cycle_flux hp.eq v
        rw [hrot] at h
        exact h
      have hd₀ : d 0 = d 1 := by simpa only [d, Nat.add_zero] using hv₀
      have hd₁ : d 1 ≠ d 2 := hv₁
      have hd₂ : d 2 ≠ d 3 := hv₂
      have hd₃ : d 3 ≠ d 4 := hv₃
      let small : Nat → Fin 3 := fun j => d (skipThree j)
      have hnew : 3 * t + 1 + 1 = 3 * t + 2 := by omega
      have hold : 3 * t + 1 + 4 = n := by dsimp [n]; omega
      have hskip : skipThree (3 * t + 2) = n := by
        change 3 * t + 1 + 4 = n
        exact hold
      have hsmallCycle : small (3 * t + 2) = small 0 := by
        change d (skipThree (3 * t + 2)) = d (skipThree 0)
        rw [hskip]
        exact hd.eq
      have hsmallBad : (badIndexPairs small (3 * t + 2)).card ≤ t := by
        have h := skipThree_badPairs_card d (3 * t + 1) hd₀
        rw [hnew, hold] at h
        change (badIndexPairs small (3 * t + 2)).card + 1 ≤ (badIndexPairs d n).card at h
        omega
      have hwind := ih small hsmallCycle hsmallBad
      have hsurgery := skipThree_flux_bound d (3 * t + 1) hd₀ hd₁ hd₂ hd₃
      rw [hnew, hold] at hsurgery
      change partialSum (directionStep d 1) n ≤
        partialSum (directionStep small 1) (3 * t + 2) + 3 at hsurgery
      omega

/-- A path gaining more height than its length forces more than `t` monochromatic edges. -/
theorem winding_forces_bad_edges (t : Nat) (c : Nat → Fin 3) (f : Nat → Int)
    (hcyc : c (3 * t + 2) = c 0)
    (hstep : ∀ j < 3 * t + 1, f j ≤ directionStep c 1 j)
    (hgain : 3 * (t : Int) + 1 < partialSum f (3 * t + 1)) :
    t < (badIndexPairs c (3 * t + 2)).card := by
  by_contra h
  have hbound := andrasfai_cycle_flux_le t c hcyc (by omega)
  have hpath := partialSum_mono f (directionStep c 1) (3 * t + 1) hstep
  have hlast := maxStep_cases (c (3 * t + 1)) (c (3 * t + 2))
  change partialSum (directionStep c 1) ((3 * t + 1) + 1) ≤ 3 * (t : Int) at hbound
  rw [partialSum] at hbound
  change partialSum (directionStep c 1) (3 * t + 1) +
    maxStep (c (3 * t + 1)) (c (3 * t + 2)) ≤ 3 * (t : Int) at hbound
  omega

/-- A proper connection is proper at every translate, not just at one selected edge. -/
def GoodDirection {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∀ v, c v ≠ c (v + s)

def ThreeStepReachable {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∃ a b d : A, a + b + d = s ∧ GoodDirection c a ∧ GoodDirection c b ∧ GoodDirection c d

theorem badIndexPairs_le_of_embedding {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : V → Fin 3) (f : Nat → V) (n : Nat)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hadj : ∀ i < n, ∀ j < n, i < j → (j - i) % 3 = 1 → G.Adj (f i) (f j)) :
    (badIndexPairs (fun j => c (f j)) n).card ≤ (badEdges G c).ncard := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let S := badIndexPairs (fun j => c (f j)) n
  let edge : S → badEdges G c := fun p => ⟨s(f p.val.1, f p.val.2), by
    obtain ⟨hi, hj, hij, hd, hc⟩ := (mem_badIndexPairs _ _ _ _).mp p.property
    exact ⟨f p.val.1, f p.val.2, rfl, hadj _ hi _ hj hij hd, hc⟩⟩
  have hedge : Function.Injective edge := by
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hp'⟩ he
    obtain ⟨hi, hj, hij, _, _⟩ := (mem_badIndexPairs _ _ _ _).mp hp
    obtain ⟨hi', hj', hij', _, _⟩ := (mem_badIndexPairs _ _ _ _).mp hp'
    have hsym : s(f i, f j) = s(f i', f j') := congrArg Subtype.val he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hsym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext (hinj i hi i' hi' h₁) (hinj j hj j' hj' h₂)
    · have hx := hinj i hi j' hj' h₁
      have hy := hinj j hj i' hi' h₂
      omega
  have hcard := Fintype.card_le_of_injective edge hedge
  simpa only [S, Fintype.card_coe, Set.fintypeCard_eq_ncard] using hcard

/-- The graph-theoretic form of the winding bound, for an embedded gap. -/
theorem path_gain_le_of_badEdges_bound {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : V → Fin 3) (t : Nat) (f : Nat → V) (δ : Nat → Int)
    (hinj : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2, f i = f j → i = j)
    (hadj : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2,
      i < j → (j - i) % 3 = 1 → G.Adj (f i) (f j))
    (hbad : (badEdges G c).ncard ≤ t)
    (hstep : ∀ j < 3 * t + 1, δ j ≤ maxStep (c (f j)) (c (f (j + 1)))) :
    partialSum δ (3 * t + 1) ≤ 3 * (t : Int) + 1 := by
  let C : Nat → Fin 3 := fun j => c (f j)
  let p := periodicColor C (3 * t + 2)
  have hp : p (3 * t + 2) = p 0 := (periodicColor_periodic C (3 * t + 2)).eq
  have hlocal : (badIndexPairs p (3 * t + 2)).card ≤ t := by
    dsimp [p]
    rw [badIndexPairs_periodicColor]
    exact (badIndexPairs_le_of_embedding G c f _ hinj hadj).trans hbad
  have hstep' : ∀ j < 3 * t + 1, δ j ≤ directionStep p 1 j := by
    intro j hj
    simpa only [directionStep, p, periodicColor, Nat.mod_eq_of_lt (by omega : j < 3 * t + 2),
      Nat.mod_eq_of_lt (by omega : j + 1 < 3 * t + 2)] using hstep j hj
  by_contra hg
  have h := winding_forces_bad_edges t p δ hp hstep' (by omega)
  omega

def SignedDistinct {A : Type*} [Neg A] (a b : A) : Prop := a ≠ b ∧ a ≠ -b

theorem SignedDistinct.symm {A : Type*} [InvolutiveNeg A] {a b : A}
    (h : SignedDistinct a b) : SignedDistinct b a := by
  refine ⟨h.1.symm, ?_⟩
  intro he
  apply h.2
  simpa only [neg_neg] using (congrArg Neg.neg he).symm

/-- Distinct inverse direction pairs that are all bad supply distinct bad undirected edges. -/
theorem card_bad_direction_family_le {A I : Type*} [AddCommGroup A] [Finite A] [Fintype I]
    (G : SimpleGraph A) (c : A → Fin 3) (s : I → A)
    (hsep : ∀ i j, i ≠ j → SignedDistinct (s i) (s j))
    (hadj : ∀ i v, G.Adj v (v + s i)) (hbad : ∀ i, ¬ GoodDirection c (s i)) :
    Fintype.card I ≤ (badEdges G c).ncard := by
  classical
  let : Fintype A := Fintype.ofFinite A
  have hex : ∀ i, ∃ v, c v = c (v + s i) := by
    intro i
    have hi := hbad i
    change ¬ ∀ v, c v ≠ c (v + s i) at hi
    push Not at hi
    exact hi
  let v : I → A := fun i => (hex i).choose
  have hv (i : I) : c (v i) = c (v i + s i) := (hex i).choose_spec
  let edge : I → badEdges G c := fun i =>
    ⟨s(v i, v i + s i), v i, v i + s i, rfl, hadj i (v i), hv i⟩
  have hinj : Function.Injective edge := by
    intro i j he
    by_contra hij
    have hsym : s(v i, v i + s i) = s(v j, v j + s j) := congrArg Subtype.val he
    have hdir := connection_edge_injective (hsep i j hij).2 hsym
    exact (hsep i j hij).1 hdir.1
  have hcard := Fintype.card_le_of_injective edge hinj
  simpa only [Set.fintypeCard_eq_ncard] using hcard

theorem exists_good_direction {A I : Type*} [AddCommGroup A] [Finite A] [Fintype I]
    (G : SimpleGraph A) (c : A → Fin 3) (s : I → A)
    (hsep : ∀ i j, i ≠ j → SignedDistinct (s i) (s j))
    (hadj : ∀ i v, G.Adj v (v + s i))
    (hsize : (badEdges G c).ncard < Fintype.card I) : ∃ i, GoodDirection c (s i) := by
  by_contra hnone
  have hbad : ∀ i, ¬ GoodDirection c (s i) := fun i hi => hnone ⟨i, hi⟩
  exact (card_bad_direction_family_le G c s hsep hadj hbad).not_gt hsize

/-- Among `r` disjoint three-step words avoiding a bad target direction, one word is wholly proper. -/
theorem exists_good_word {A : Type*} [AddCommGroup A] [Finite A]
    (G : SimpleGraph A) (c : A → Fin 3) (r : Nat) (target : A) (W : Fin r → Fin 3 → A)
    (htarget : ∀ v, G.Adj v (v + target))
    (hbadTarget : ¬ GoodDirection c target)
    (hadj : ∀ i p v, G.Adj v (v + W i p))
    (havoid : ∀ i p, SignedDistinct target (W i p))
    (hdisjoint : ∀ i j, i ≠ j → ∀ p q, SignedDistinct (W i p) (W j q))
    (hbad : (badEdges G c).ncard ≤ r) : ∃ i, ∀ p, GoodDirection c (W i p) := by
  classical
  by_contra hnone
  have hex : ∀ i, ∃ p, ¬ GoodDirection c (W i p) := by
    intro i
    have hi : ¬ ∀ p, GoodDirection c (W i p) := fun hi => hnone ⟨i, hi⟩
    push Not at hi
    exact hi
  let p : Fin r → Fin 3 := fun i => (hex i).choose
  let s : Option (Fin r) → A
    | none => target
    | some i => W i (p i)
  have hsadj : ∀ i v, G.Adj v (v + s i) := by
    intro i v
    cases i with
    | none => exact htarget v
    | some i => exact hadj i (p i) v
  have hsbad : ∀ i, ¬ GoodDirection c (s i) := by
    intro i
    cases i with
    | none => exact hbadTarget
    | some i => exact (hex i).choose_spec
  have hssep : ∀ i j, i ≠ j → SignedDistinct (s i) (s j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact havoid j (p j)
    | some i =>
      cases j with
      | none => exact (havoid i (p i)).symm
      | some j => exact hdisjoint i j (fun he => hij (congrArg some he)) (p i) (p j)
  have hcard := card_bad_direction_family_le G c s hssep hsadj hsbad
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  omega

theorem GoodDirection.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : GoodDirection c s) : GoodDirection c (-s) := by
  intro v
  have h := hs (v + -s)
  simpa only [add_assoc, neg_add_cancel, add_zero] using h.symm

theorem GoodDirection.threeStepReachable {A : Type*} [AddCommGroup A]
    {c : A → Fin 3} {s : A} (hs : GoodDirection c s) : ThreeStepReachable c s :=
  ⟨s, s, -s, by simp only [add_assoc, add_neg_cancel, add_zero], hs, hs, hs.neg⟩

/-- A family of translated three-step words with mutually disjoint inverse direction pairs. -/
def HasRobustWords {A : Type*} [AddCommGroup A] (G : SimpleGraph A) (r : Nat) (s : A) : Prop :=
  ∃ W : Fin r → Fin 3 → A,
    (∀ i, W i 0 + W i 1 + W i 2 = s) ∧
    (∀ i p v, G.Adj v (v + W i p)) ∧
    (∀ i p, SignedDistinct s (W i p)) ∧
    (∀ i j, i ≠ j → ∀ p q, SignedDistinct (W i p) (W j q))

theorem threeStepReachable_of_robust_words {A : Type*} [AddCommGroup A] [Finite A]
    (G : SimpleGraph A) (c : A → Fin 3) {r : Nat} {s : A}
    (hs : ∀ v, G.Adj v (v + s)) (hwords : HasRobustWords G r s)
    (hbad : (badEdges G c).ncard ≤ r) : ThreeStepReachable c s := by
  by_cases hg : GoodDirection c s
  · exact hg.threeStepReachable
  obtain ⟨W, hsum, hadj, havoid, hdisjoint⟩ := hwords
  obtain ⟨i, hi⟩ := exists_good_word G c r s W hs hg hadj havoid hdisjoint hbad
  exact ⟨W i 0, W i 1, W i 2, hsum i, hi 0, hi 1, hi 2⟩

theorem flux_exceeds_period_of_positive_deficit {n : Nat} (hn : 0 < n) {x z W : Int}
    (hflux : W = 3 * (n : Int) + 6 * x + 6 * n * z)
    (hdef : 0 < characterDeficit n x) : (n : Int) < W ∨ W < -(n : Int) := by
  by_contra h
  have hlo : -(n : Int) ≤ W := by omega
  have hhi : W ≤ (n : Int) := by omega
  have hzero := characterDeficit_le_of_flux hn (show (0 : Int) ≤ 0 by omega) hflux
    (by omega : -(n : Int) - 2 * 0 ≤ W) (by omega : W ≤ (n : Int) + 2 * 0)
  omega

theorem partialSum_eq_sum_range (f : Nat → Int) (n : Nat) :
    partialSum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, ih, Finset.sum_range_succ]

theorem partialSum_zmod_eq_sum {n : Nat} [NeZero n] (f : ZMod n → Int) :
    partialSum (fun j => f (j : ZMod n)) n = ∑ v : ZMod n, f v := by
  rw [partialSum_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_bijective (fun j : Fin n => (j.val : ZMod n)) _ _ _ (fun _ => rfl)
  refine ⟨?_, fun v => ⟨⟨v.val, ZMod.val_lt v⟩, ZMod.natCast_zmod_val v⟩⟩
  intro i j h
  exact Fin.ext (((ZMod.natCast_eq_natCast_iff i.val j.val n).mp h).eq_of_lt_of_lt
    i.isLt j.isLt)

def groupWordStep {A : Type*} [Add A] (c : A → Fin 3) (a b d v : A) : Int :=
  maxStep (c v) (c (v + a)) + maxStep (c (v + a)) (c (v + a + b)) +
    maxStep (c (v + a + b)) (c (v + a + b + d))

theorem groupWordStep_cases {A : Type*} [Add A] (c : A → Fin 3) {a b d : A}
    (ha : GoodDirection c a) (hb : GoodDirection c b) (hd : GoodDirection c d) (v : A) :
    groupWordStep c a b d v = -3 ∨ groupWordStep c a b d v = -1 ∨
      groupWordStep c a b d v = 1 ∨ groupWordStep c a b d v = 3 := by
  have h₁ := maxStep_of_ne (ha v)
  have h₂ := maxStep_of_ne (hb (v + a))
  have h₃ := maxStep_of_ne (hd (v + a + b))
  dsimp [groupWordStep]
  omega

theorem groupWordStep_mod_three {A : Type*} [AddSemigroup A] (c : A → Fin 3)
    (a b d v : A) :
    groupWordStep c a b d v % 3 = ((c (v + (a + b + d))).val - (c v).val : Int) % 3 := by
  have h₁ := maxStep_mod_three (c v) (c (v + a))
  have h₂ := maxStep_mod_three (c (v + a)) (c (v + a + b))
  have h₃ := maxStep_mod_three (c (v + a + b)) (c (v + a + b + d))
  dsimp [groupWordStep]
  simp only [add_assoc] at *
  omega

theorem group_direction_flat {A : Type*} [AddCommGroup A] (c : A → Fin 3)
    {u s : A} (hu : GoodDirection c u) (hs : GoodDirection c s) (v : A) :
    maxStep (c (v + u)) (c (v + u + s)) - maxStep (c v) (c (v + s)) =
      maxStep (c (v + s)) (c (v + s + u)) - maxStep (c v) (c (v + u)) := by
  have hc : v + u + s = v + s + u := by abel
  have hsq := proper_square_sum_zero (hu v) (hs (v + u))
    (by simpa only [hc] using (hu (v + s)).symm) (hs v).symm
  have hr₁ := maxStep_reverse (hs v)
  have hr₂ := maxStep_reverse (hu (v + s))
  rw [hc] at hsq ⊢
  omega

theorem groupWordStep_flat {A : Type*} [AddCommGroup A] (c : A → Fin 3)
    {u a b d : A} (hu : GoodDirection c u) (ha : GoodDirection c a)
    (hb : GoodDirection c b) (hd : GoodDirection c d) (v : A) :
    groupWordStep c a b d (v + u) - groupWordStep c a b d v =
      maxStep (c (v + (a + b + d))) (c (v + (a + b + d) + u)) -
        maxStep (c v) (c (v + u)) := by
  have h₁ := group_direction_flat c hu ha v
  have h₂ := group_direction_flat c hu hb (v + a)
  have h₃ := group_direction_flat c hu hd (v + a + b)
  dsimp [groupWordStep]
  have e₁ : v + a + u = v + u + a := by abel
  have e₂ : v + a + b + u = v + u + a + b := by abel
  simp only [← add_assoc, e₁, e₂] at h₁ h₂ h₃ ⊢
  omega

/-- A three-step height increment, including its compatibility with a proper base direction. -/
structure IsColorLift {A : Type*} [Add A] (c : A → Fin 3) (u s : A) (e : A → Int) : Prop where
  odd : ∀ v, e v % 2 = 1
  mod_three : ∀ v, e v % 3 = ((c (v + s)).val - (c v).val : Int) % 3
  bound : ∀ v, -3 ≤ e v ∧ e v ≤ 3
  flat : ∀ v, e (v + u) - e v =
    maxStep (c (v + s)) (c (v + s + u)) - maxStep (c v) (c (v + u))

theorem exists_colorLift {A : Type*} [AddCommGroup A] (c : A → Fin 3) {u s : A}
    (hu : GoodDirection c u) (hs : ThreeStepReachable c s) :
    ∃ e : A → Int, IsColorLift c u s e := by
  obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := hs
  refine ⟨groupWordStep c a b d, ?_⟩
  refine ⟨?_, groupWordStep_mod_three c a b d, ?_, groupWordStep_flat c hu ha hb hd⟩
  · intro v
    have hw := groupWordStep_cases c ha hb hd v
    omega
  · intro v
    have hw := groupWordStep_cases c ha hb hd v
    omega

theorem IsColorLift.max_bounds {A : Type*} [Add A] {c : A → Fin 3} {u s : A}
    {e : A → Int} (he : IsColorLift c u s e) (v : A) :
    e v ≤ maxStep (c v) (c (v + s)) ∧ -e v ≤ maxStep (c (v + s)) (c v) := by
  have hm := he.mod_three v
  have ho := he.odd v
  have hb := he.bound v
  have h₁ := maxStep_cases (c v) (c (v + s))
  have h₂ := maxStep_mod_three (c v) (c (v + s))
  have h₃ := maxStep_cases (c (v + s)) (c v)
  have h₄ := maxStep_mod_three (c (v + s)) (c v)
  omega

theorem sum_mul_unit {n : Nat} [NeZero n] (f : ZMod n → Int) (u : (ZMod n)ˣ) :
    (∑ v : ZMod n, f (v * (u : ZMod n))) = ∑ v : ZMod n, f v := by
  apply Fintype.sum_bijective (fun v : ZMod n => v * (u : ZMod n)) _ _ _ (fun _ => rfl)
  refine ⟨u.isUnit.mul_left_injective, ?_⟩
  intro v
  refine ⟨v * (↑u⁻¹ : ZMod n), ?_⟩
  simp only [mul_assoc, Units.inv_mul, mul_one]

/-- A single cyclic character controls every compatible lift, for any proper unit direction. -/
theorem exists_group_flux_character {n : Nat} [NeZero n] (c : ZMod n → Fin 3)
    (u : (ZMod n)ˣ) :
    ∃ K : Int, ∀ (s : ZMod n) (e : ZMod n → Int), IsColorLift c u s e →
      ∃ z : Int, (∑ v : ZMod n, e v) = 3 * (n : Int) + 6 * K * s.val + 6 * n * z := by
  let C : Nat → Fin 3 := fun j => c ((j : ZMod n) * (u : ZMod n))
  have hc : Function.Periodic C n := by
    intro j
    simp only [C, Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨K, hK⟩ := exists_flux_character C (directionStep C 1)
    (by simpa using hc 0) (directionStep_period C hc 1)
    (fun _ => maxStep_mod_three _ _) (fun _ => maxStep_mod_two _ _)
  refine ⟨K * ((↑u⁻¹ : ZMod n).val : Int), ?_⟩
  intro s e he
  let a := (s * (↑u⁻¹ : ZMod n)).val
  let E : Nat → Int := fun j => e ((j : ZMod n) * (u : ZMod n))
  have ha : (a : ZMod n) * (u : ZMod n) = s := by
    simp only [a, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
  have hflat : ∀ v, E (v + 1) - E v = directionStep C 1 (v + a) - directionStep C 1 v := by
    intro v
    simpa only [E, C, directionStep, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ha,
      add_assoc] using he.flat ((v : ZMod n) * (u : ZMod n))
  obtain ⟨z, hz⟩ := hK a E hflat
    (by simpa only [E, C, Nat.cast_zero, zero_mul, ha, zero_add] using he.mod_three 0)
    (by simpa only [E, Nat.cast_zero, zero_mul] using he.odd 0)
  have hsum : partialSum E n = ∑ v : ZMod n, e v := by
    exact (partialSum_zmod_eq_sum (fun v => e (v * (u : ZMod n)))).trans (sum_mul_unit e u)
  rw [hsum] at hz
  have hcongr : (a : ZMod n) =
      (((s.val : Int) * ((↑u⁻¹ : ZMod n).val : Int) : Int) : ZMod n) := by
    simp only [a, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiv : (n : Int) ∣ (s.val : Int) * ((↑u⁻¹ : ZMod n).val : Int) - (a : Int) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (by simpa only [Int.cast_natCast] using hcongr)
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨z - K * w, ?_⟩
  have ha' : (a : Int) = (s.val : Int) * ((↑u⁻¹ : ZMod n).val : Int) - (n : Int) * w := by
    linarith
  rw [hz, ha']
  ring

theorem IsColorLift.bad_bounds {A : Type*} [Add A] {c : A → Fin 3}
    {u s : A} {e : A → Int} (he : IsColorLift c u s e) (v : A) :
    -1 - 2 * (if c v = c (v + s) then (1 : Int) else 0) ≤ e v ∧
      e v ≤ 1 + 2 * (if c v = c (v + s) then (1 : Int) else 0) := by
  by_cases hv : c v = c (v + s)
  · have h := he.bound v
    simp only [if_pos hv]
    omega
  · have hb := he.max_bounds v
    have h₁ := maxStep_of_ne hv
    have h₂ := maxStep_of_ne (Ne.symm hv)
    simp only [if_neg hv]
    omega

theorem IsColorLift.flux_bounds {n : Nat} [NeZero n] {c : ZMod n → Fin 3}
    {u s : ZMod n} {e : ZMod n → Int} (he : IsColorLift c u s e) :
    -(n : Int) - 2 * ({v : ZMod n | c v = c (v + s)}.ncard : Int) ≤ ∑ v, e v ∧
      (∑ v, e v) ≤ (n : Int) + 2 * ({v : ZMod n | c v = c (v + s)}.ncard : Int) := by
  classical
  have hcount : (∑ v : ZMod n, if c v = c (v + s) then (1 : Int) else 0) =
      ({v : ZMod n | c v = c (v + s)}.ncard : Int) := by
    have hset : Finset.univ.filter (fun v : ZMod n => c v = c (v + s)) =
        {v : ZMod n | c v = c (v + s)}.toFinset := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    rw [Finset.sum_boole, hset, Set.ncard_eq_toFinset_card']
  have hlo := Finset.sum_le_sum (fun (v : ZMod n) (_ : v ∈ Finset.univ) => (he.bad_bounds v).1)
  have hhi := Finset.sum_le_sum (fun (v : ZMod n) (_ : v ∈ Finset.univ) => (he.bad_bounds v).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_neg, mul_one, hcount] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem IsColorLift.deficit_le {n : Nat} [NeZero n] {c : ZMod n → Fin 3}
    {u s : ZMod n} {e : ZMod n → Int} (he : IsColorLift c u s e) {K z : Int}
    (hflux : (∑ v : ZMod n, e v) = 3 * (n : Int) + 6 * K * s.val + 6 * n * z) :
    characterDeficit n (K * (s.val : Int)) ≤ {v : ZMod n | c v = c (v + s)}.ncard := by
  have hb := he.flux_bounds
  exact characterDeficit_le_of_flux (NeZero.pos n) (Int.natCast_nonneg _)
    (by simpa only [Int.mul_assoc] using hflux) hb.1 hb.2

/-- Both the total deficit estimate and all compatible flux witnesses use the same character. -/
theorem exists_character_with_lifts {n : Nat} [NeZero n]
    (G : SimpleGraph (ZMod n)) (c : ZMod n → Fin 3) (J : Finset (ZMod n)) (u : (ZMod n)ˣ)
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a ≠ -b)
    (hadj : ∀ a ∈ J, ∀ v, G.Adj v (v + a)) (hu : GoodDirection c u)
    (hwalk : ∀ s ∈ J, ThreeStepReachable c s) :
    ∃ K : Int,
      (∑ s ∈ J, characterDeficit n (K * (s.val : Int))) ≤ (badEdges G c).ncard ∧
      (∀ s, ThreeStepReachable c s → ∃ (e : ZMod n → Int) (z : Int),
        IsColorLift c u s e ∧
          (∑ v : ZMod n, e v) = 3 * (n : Int) + 6 * K * s.val + 6 * n * z) := by
  obtain ⟨K, hK⟩ := exists_group_flux_character c u
  refine ⟨K, ?_, ?_⟩
  · have hb : ∀ s ∈ J, characterDeficit n (K * (s.val : Int)) ≤
        ({v : ZMod n | c v = c (v + s)}.ncard : Int) := by
      intro s hs
      obtain ⟨e, he⟩ := exists_colorLift c hu (hwalk s hs)
      obtain ⟨z, hz⟩ := hK s e he
      exact he.deficit_le hz
    have hsum := Finset.sum_le_sum hb
    have hcard := sum_bad_connections_le G c J hJ hadj
    have hcard' : (∑ s ∈ J, ({v : ZMod n | c v = c (v + s)}.ncard : Int)) ≤
        (badEdges G c).ncard := by exact_mod_cast hcard
    exact hsum.trans hcard'
  · intro s hs
    obtain ⟨e, he⟩ := exists_colorLift c hu hs
    obtain ⟨z, hz⟩ := hK s e he
    exact ⟨e, z, he, hz⟩

theorem ThreeStepReachable.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : ThreeStepReachable c s) : ThreeStepReachable c (-s) := by
  obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := hs
  exact ⟨-a, -b, -d, by abel, ha.neg, hb.neg, hd.neg⟩

theorem partialSum_blocks (f : Nat → Int) (q m : Nat) :
    partialSum f (m * q) = partialSum (fun b => windowSum f (b * q) q) m := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [Nat.succ_mul, partialSum_split, ih, partialSum]

theorem partialSum_reverse (f : Nat → Int) (n : Nat) :
    partialSum (fun j => f (n - 1 - j)) n = partialSum f n := by
  simp only [partialSum_eq_sum_range]
  exact Finset.sum_range_reflect f n

theorem partialSum_neg (f : Nat → Int) (n : Nat) :
    partialSum (fun j => -f j) n = -partialSum f n := by
  simp only [partialSum_eq_sum_range, Finset.sum_neg_distrib]

/-- The winding bound works in both orientations of an embedded gap. -/
theorem path_gain_bounds_of_badEdges_bound {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : V → Fin 3) (t : Nat) (f : Nat → V) (δ : Nat → Int)
    (hinj : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2, f i = f j → i = j)
    (hadj : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2,
      i < j → (j - i) % 3 = 1 → G.Adj (f i) (f j))
    (hbad : (badEdges G c).ncard ≤ t)
    (hstep : ∀ j < 3 * t + 1,
      δ j ≤ maxStep (c (f j)) (c (f (j + 1))) ∧
        -δ j ≤ maxStep (c (f (j + 1))) (c (f j))) :
    -(3 * (t : Int) + 1) ≤ partialSum δ (3 * t + 1) ∧
      partialSum δ (3 * t + 1) ≤ 3 * (t : Int) + 1 := by
  have hhi := path_gain_le_of_badEdges_bound G c t f δ hinj hadj hbad (fun j hj => (hstep j hj).1)
  let q := 3 * t + 1
  let f' : Nat → V := fun j => f (q - j)
  let δ' : Nat → Int := fun j => -δ (q - 1 - j)
  have hinj' : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2, f' i = f' j → i = j := by
    intro i hi j hj he
    have h := hinj (q - i) (by dsimp [q]; omega) (q - j) (by dsimp [q]; omega) he
    dsimp [q] at h
    omega
  have hadj' : ∀ i < 3 * t + 2, ∀ j < 3 * t + 2,
      i < j → (j - i) % 3 = 1 → G.Adj (f' i) (f' j) := by
    intro i hi j hj hij hm
    apply SimpleGraph.Adj.symm
    apply hadj (q - j) (by dsimp [q]; omega) (q - i) (by dsimp [q]; omega)
      (by dsimp [q]; omega)
    have he : q - i - (q - j) = j - i := by dsimp [q]; omega
    rw [he]
    exact hm
  have hstep' : ∀ j < 3 * t + 1, δ' j ≤ maxStep (c (f' j)) (c (f' (j + 1))) := by
    intro j hj
    have h := (hstep (q - 1 - j) (by dsimp [q]; omega)).2
    have h₁ : q - 1 - j + 1 = q - j := by dsimp [q]; omega
    have h₂ : q - 1 - j = q - (j + 1) := by omega
    rw [h₁] at h
    simpa only [δ', f', h₂] using h
  have hlo := path_gain_le_of_badEdges_bound G c t f' δ' hinj' hadj' hbad hstep'
  have hrev : partialSum δ' (3 * t + 1) = -partialSum δ (3 * t + 1) := by
    change partialSum (fun j => -δ (q - 1 - j)) q = -partialSum δ q
    rw [partialSum_neg, partialSum_reverse]
  rw [hrev] at hlo
  exact ⟨by omega, hhi⟩

theorem sum_affine_unit {n : Nat} [NeZero n] (f : ZMod n → Int)
    (x : ZMod n) (u : (ZMod n)ˣ) :
    partialSum (fun j => f (x + (j : ZMod n) * (u : ZMod n))) n = ∑ v : ZMod n, f v := by
  rw [partialSum_zmod_eq_sum (fun v => f (x + v * (u : ZMod n)))]
  apply Fintype.sum_bijective (fun v : ZMod n => x + v * (u : ZMod n)) _ _ _ (fun _ => rfl)
  refine ⟨fun v w he => u.isUnit.mul_left_injective (add_left_cancel he), ?_⟩
  intro v
  refine ⟨(v - x) * (↑u⁻¹ : ZMod n), ?_⟩
  simp only [mul_assoc, Units.inv_mul, mul_one]
  abel

theorem affine_unit_injective_on_interval {n : Nat} [NeZero n]
    (x : ZMod n) (u : (ZMod n)ˣ) (b : Nat) {i j : Nat} (hi : i < n) (hj : j < n)
    (he : x + ((b + i : Nat) : ZMod n) * (u : ZMod n) =
      x + ((b + j : Nat) : ZMod n) * (u : ZMod n)) : i = j := by
  have hc := u.isUnit.mul_left_injective (add_left_cancel he)
  simp only [Nat.cast_add] at hc
  have hc' : (i : ZMod n) = (j : ZMod n) := add_left_cancel hc
  exact ((ZMod.natCast_eq_natCast_iff i j n).mp hc').eq_of_lt_of_lt hi hj

/-- Consecutive gaps in a unit Hamiltonian order contain their full Andrásfai graphs. -/
def HasAndrasfaiGaps {n : Nat} (G : SimpleGraph (ZMod n)) (a : (ZMod n)ˣ) (t : Nat) : Prop :=
  ∃ (m : Nat) (x : ZMod n), n = m * (3 * t + 1) ∧
    ∀ b < m, ∀ i < 3 * t + 2, ∀ j < 3 * t + 2, i < j → (j - i) % 3 = 1 →
      G.Adj (x + ((b * (3 * t + 1) + i : Nat) : ZMod n) * (a : ZMod n))
        (x + ((b * (3 * t + 1) + j : Nat) : ZMod n) * (a : ZMod n))

/-- Few bad edges bound the flux in any unit direction whose cycle has filled gaps. -/
theorem flux_bounds_of_andrasfai_gaps {n : Nat} [NeZero n]
    (G : SimpleGraph (ZMod n)) (c : ZMod n → Fin 3) (a : (ZMod n)ˣ) {t : Nat}
    (ht : 3 * t + 1 < n) (hgaps : HasAndrasfaiGaps G a t)
    (hbad : (badEdges G c).ncard ≤ t) (e : ZMod n → Int)
    (hstep : ∀ v, e v ≤ maxStep (c v) (c (v + (a : ZMod n))) ∧
      -e v ≤ maxStep (c (v + (a : ZMod n))) (c v)) :
    -(n : Int) ≤ ∑ v : ZMod n, e v ∧ (∑ v : ZMod n, e v) ≤ (n : Int) := by
  obtain ⟨m, x, hn, hg⟩ := hgaps
  let q := 3 * t + 1
  let F : Nat → Int := fun j => e (x + (j : ZMod n) * (a : ZMod n))
  have hgap : ∀ b < m, -(3 * (t : Int) + 1) ≤ windowSum F (b * q) q ∧
      windowSum F (b * q) q ≤ 3 * (t : Int) + 1 := by
    intro b hb
    let f : Nat → ZMod n := fun j => x + ((b * q + j : Nat) : ZMod n) * (a : ZMod n)
    apply path_gain_bounds_of_badEdges_bound G c t f (fun j => F (b * q + j))
    · intro i hi j hj he
      exact affine_unit_injective_on_interval x a (b * q) (by omega) (by omega) he
    · exact hg b hb
    · exact hbad
    · intro j _
      have hnext : f (j + 1) = f j + (a : ZMod n) := by
        dsimp [f]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        abel
      change e (f j) ≤ maxStep (c (f j)) (c (f (j + 1))) ∧
        -e (f j) ≤ maxStep (c (f (j + 1))) (c (f j))
      rw [hnext]
      exact hstep (f j)
  have hhi := partialSum_le (fun b => windowSum F (b * q) q) (3 * (t : Int) + 1) m
    (fun b hb => (hgap b hb).2)
  have hlo := partialSum_le (fun b => -windowSum F (b * q) q) (3 * (t : Int) + 1) m
    (fun b hb => by have h := (hgap b hb).1; omega)
  rw [partialSum_neg, ← partialSum_blocks, ← hn] at hlo
  rw [← partialSum_blocks, ← hn] at hhi
  have hsum : partialSum F n = ∑ v : ZMod n, e v := sum_affine_unit e x a
  have hn' : (n : Int) = (m : Int) * (3 * (t : Int) + 1) := by exact_mod_cast hn
  rw [hsum, ← hn'] at hlo hhi
  exact ⟨by omega, hhi⟩

/-- A finite construction criterion for the full robustness and vertex criticality at four colors. -/
theorem robust_of_filled_gaps {n : Nat} [NeZero n] {I : Type*} [Fintype I]
    (G : SimpleGraph (ZMod n)) (J : Finset (ZMod n)) (a : I → (ZMod n)ˣ) {r t : Nat}
    (hrt : r ≤ t) (htn : 3 * t + 1 < n) (hsize : r < Fintype.card I)
    (hJ : ∀ s ∈ J, ∀ s' ∈ J, s ≠ -s')
    (hadj : ∀ s ∈ J, ∀ v, G.Adj v (v + s))
    (hsep : ∀ i j, i ≠ j → SignedDistinct (a i : ZMod n) (a j : ZMod n))
    (hrep : ∀ i, (a i : ZMod n) ∈ J ∨ -(a i : ZMod n) ∈ J)
    (hwords : ∀ s ∈ J, HasRobustWords G r s)
    (hgaps : ∀ i, HasAndrasfaiGaps G (a i) t)
    (hcharacter : ∀ K : Int, (∑ s ∈ J, characterDeficit n (K * (s.val : Int))) ≤ (r : Int) →
      ∃ i, 0 < characterDeficit n (K * ((a i : ZMod n).val : Int))) :
    ∀ c : ZMod n → Fin 3, r < (badEdges G c).ncard := by
  intro c
  by_contra hmany
  have hbad : (badEdges G c).ncard ≤ r := by omega
  have haadj : ∀ i v, G.Adj v (v + (a i : ZMod n)) := by
    intro i v
    rcases hrep i with hi | hi
    · exact hadj _ hi v
    · have h := (hadj _ hi (v + (a i : ZMod n))).symm
      simpa only [add_assoc, add_neg_cancel, add_zero] using h
  obtain ⟨i₀, hi₀⟩ := exists_good_direction G c (fun i => (a i : ZMod n)) hsep haadj
    (hbad.trans_lt hsize)
  have hwalk : ∀ s ∈ J, ThreeStepReachable c s := fun s hs =>
    threeStepReachable_of_robust_words G c (hadj s hs) (hwords s hs) hbad
  obtain ⟨K, hK, hlifts⟩ := exists_character_with_lifts G c J (a i₀) hJ hadj hi₀ hwalk
  have hKr : (∑ s ∈ J, characterDeficit n (K * (s.val : Int))) ≤ (r : Int) :=
    hK.trans (by exact_mod_cast hbad)
  obtain ⟨i, hi⟩ := hcharacter K hKr
  have hai : ThreeStepReachable c (a i : ZMod n) := by
    rcases hrep i with hi | hi
    · exact hwalk _ hi
    · simpa only [neg_neg] using (hwalk _ hi).neg
  obtain ⟨e, z, he, hz⟩ := hlifts (a i : ZMod n) hai
  have hb := flux_bounds_of_andrasfai_gaps G c (a i) htn (hgaps i) (hbad.trans hrt) e he.max_bounds
  have hlarge := flux_exceeds_period_of_positive_deficit (NeZero.pos n)
    (by simpa only [Int.mul_assoc] using hz) hi
  omega

/-- The integral character deficit agrees with the natural-number form used in the reduction. -/
theorem characterDeficit_eq_nat {n : Nat} [NeZero n] (K : Int) (s : ZMod n) :
    characterDeficit n (K * (s.val : Int)) =
      ((n - 3 * min ((K : ZMod n) * s).val (n - ((K : ZMod n) * s).val) : Nat) : Int) := by
  have hcast : ((K * (s.val : Int) : Int) : ZMod n) = (K : ZMod n) * s := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hv : (K * (s.val : Int)) % (n : Int) = ((((K : ZMod n) * s).val : Nat) : Int) := by
    rw [← hcast, ZMod.val_intCast]
  have hlt := ZMod.val_lt ((K : ZMod n) * s)
  unfold characterDeficit
  rw [hv]
  generalize ((K : ZMod n) * s).val = v at hlt ⊢
  omega

end Erdos944Proof

theorem OMA.solution : OMA.R_Erdos944_erdos_944_R1_H1_R1.H3 := by
  intro r t n hrt htn hn hq a S J G hdata hS hchord D hD hcol
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8⟩ := hdata
  have : NeZero n := ⟨by omega⟩
  have : NeZero (3 * t + 1) := ⟨by omega⟩
  obtain ⟨c⟩ := hcol
  have hsize : r < Fintype.card (ZMod (3 * t + 1)) := by
    rw [ZMod.card]
    omega
  have hJ : ∀ s ∈ J, ∀ s' ∈ J, s ≠ -s' := by
    intro s hs s' hs' he
    rw [he] at hs
    exact hA6 s' hs' hs
  have hadj : ∀ s ∈ J, ∀ v, G.Adj v (v + s) := fun s hs v => hS s (hA4 hs) v
  have hsep : ∀ i j, i ≠ j → Erdos944Proof.SignedDistinct (a i : ZMod n) (a j : ZMod n) :=
    fun i j hij => hA2 i j hij
  have hrep : ∀ i, (a i : ZMod n) ∈ J ∨ -(a i : ZMod n) ∈ J := fun i => hA5 _ (hA1 i)
  have hwords : ∀ s ∈ J, Erdos944Proof.HasRobustWords G r s := by
    intro s hs
    obtain ⟨w, hsum, hmem, hsep'⟩ := hA7 s hs
    refine ⟨w, fun i => (Fin.sum_univ_three (w i)).symm.trans (hsum i),
      fun i p v => hS _ (hmem i p).1 v, fun i p => ?_, fun i j hij p q => hsep' i j hij p q⟩
    refine ⟨fun h => (hmem i p).2.1 h.symm, fun h => (hmem i p).2.2 ?_⟩
    rw [h, neg_neg]
  have hgaps : ∀ i, Erdos944Proof.HasAndrasfaiGaps G (a i) t := by
    intro i
    have hx : ZMod.castHom hq (ZMod (3 * t + 1)) ((i.val : Nat) : ZMod n) = i := by
      simp only [map_natCast, ZMod.natCast_zmod_val]
    refine ⟨n / (3 * t + 1), ((i.val : Nat) : ZMod n), (Nat.div_mul_cancel hq).symm, ?_⟩
    intro b _ j hj k hk hjk hd
    by_cases h1 : k = j + 1
    · subst h1
      have e2 : ((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) + (j + 1) : Nat) : ZMod n) * (a i : ZMod n) =
          (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) + j : Nat) : ZMod n) * (a i : ZMod n)) +
            (a i : ZMod n) := by
        push_cast
        ring
      have h4 := hS _ (hA1 i)
        (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) + j : Nat) : ZMod n) * (a i : ZMod n))
      rw [← e2] at h4
      exact h4
    · have hzero : ((b * (3 * t + 1) : Nat) : ZMod (3 * t + 1)) = 0 := by
        simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      have hbase : ZMod.castHom hq (ZMod (3 * t + 1))
          (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n)) = i := by
        simpa only [map_add, map_mul, map_natCast, hzero, zero_mul, add_zero] using hx
      have h2 : G.Adj
          ((((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n)) +
            (a i : ZMod n) * (j : ZMod n))
          ((((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n)) +
            (a i : ZMod n) * ((j + (k - j) : Nat) : ZMod n)) := by
        have h3 := hchord (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n))
          j (k - j) (by omega) (by omega) hd
        simpa only [hbase] using h3
      have hk' : j + (k - j) = k := by omega
      rw [hk'] at h2
      have e1 : ((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) + j : Nat) : ZMod n) * (a i : ZMod n) =
          (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n)) +
            (a i : ZMod n) * (j : ZMod n) := by
        push_cast
        ring
      have e2 : ((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) + k : Nat) : ZMod n) * (a i : ZMod n) =
          (((i.val : Nat) : ZMod n) + ((b * (3 * t + 1) : Nat) : ZMod n) * (a i : ZMod n)) +
            (a i : ZMod n) * (k : ZMod n) := by
        push_cast
        ring
      rw [← e1, ← e2] at h2
      exact h2
  have hcharacter : ∀ K : Int, (∑ s ∈ J, Erdos944Proof.characterDeficit n (K * (s.val : Int))) ≤ (r : Int) →
      ∃ i, 0 < Erdos944Proof.characterDeficit n (K * ((a i : ZMod n).val : Int)) := by
    intro K hK
    have hsum : (∑ s ∈ J, (n - 3 * min ((K : ZMod n) * s).val (n - ((K : ZMod n) * s).val))) ≤ r := by
      have hcast : ((∑ s ∈ J, (n - 3 * min ((K : ZMod n) * s).val
          (n - ((K : ZMod n) * s).val)) : Nat) : Int) ≤ (r : Int) := by
        calc ((∑ s ∈ J, (n - 3 * min ((K : ZMod n) * s).val
              (n - ((K : ZMod n) * s).val)) : Nat) : Int)
            = ∑ s ∈ J, Erdos944Proof.characterDeficit n (K * (s.val : Int)) := by
              rw [Nat.cast_sum]
              exact Finset.sum_congr rfl (fun s _ => (Erdos944Proof.characterDeficit_eq_nat K s).symm)
          _ ≤ (r : Int) := hK
      exact Nat.cast_le.mp hcast
    obtain ⟨i, hi⟩ := hA8 (K : ZMod n) hsum
    refine ⟨i, ?_⟩
    rw [Erdos944Proof.characterDeficit_eq_nat]
    exact_mod_cast Nat.sub_pos_of_lt hi
  have key := Erdos944Proof.robust_of_filled_gaps G J a hrt htn hsize hJ hadj hsep hrep hwords hgaps
    hcharacter c
  have hsub := Erdos944Proof.badEdges_subset_of_deleted G (D : Set (Sym2 (ZMod n))) c
  have hle : (Erdos944Proof.badEdges G c).ncard ≤ D.card := by
    calc (Erdos944Proof.badEdges G c).ncard ≤ (D : Set (Sym2 (ZMod n))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet D)
      _ = D.card := Set.ncard_coe_finset D
  exact absurd (key.trans_le (hle.trans hD)) (lt_irrefl r)
