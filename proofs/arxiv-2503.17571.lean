import OMAStatements.S_arxiv_2503_17571

open OMA.S_arxiv_2503_17571

private def appendBit (s : Finset ℕ) (x v : ℕ) : Finset ℕ :=
  if v % 2 = 1 then insert x s else s

private def encode : Finset ℕ × ℕ × ℕ → Finset ℕ × HookPair
  | (s, a, b) =>
    if a = 0 then
      (insert (if b % 2 = 0 then 1 else 2) s, .mixed (b / 2 + 1) 0)
    else
      let c := (a-1)/2
      let d := (b-1-(a-1)%2)/2
      (appendBit (appendBit s 1 (b-a)) 2 (a-1), .horizontal (c+1) (d+2))

private theorem boundedDigit {x L : ℕ} (hx : 0 < x) (hL : x < 2*L) :
    ∃ k i : ℕ, i < L ∧ x = 2^k * (2*i+1) := by
  obtain ⟨k, m, ⟨i, hi⟩, hm⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hk : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have hle : m ≤ x := by rw [hm]; nlinarith
  exact ⟨k, i, by omega, by rw [hm, hi]⟩

private theorem weight_bit {s : Finset ℕ} {x : ℕ} (v : ℕ) (hx : x ∉ s) :
    weight (appendBit s x v) = weight s + x * (v % 2) := by
  by_cases h : v % 2 = 1
  · simp [appendBit, h, weight, Finset.sum_insert, hx, Nat.add_comm]
  · have h0 : v % 2 = 0 := by omega
    simp [appendBit, h0]

private theorem maps (L n : ℕ) : Set.MapsTo encode (distinctPairs L n) (oddPairs L n) := by
  rintro ⟨s, a, b⟩ ⟨hab, hbL, hs, hw⟩
  change a ≤ b at hab
  change b + 4 ≤ L at hbL
  change ∀ z ∈ s, 3 ≤ z ∧ z + 2 ≤ L at hs
  change weight s + 6 + a + b = n at hw
  have h1 : 1 ∉ s := fun h => by have := (hs 1 h).1; omega
  have h2 : 2 ∉ s := fun h => by have := (hs 2 h).1; omega
  have hbase (z : ℕ) (hz : z ∈ s) := boundedDigit
    (show 0 < z by have := (hs z hz).1; omega)
    (show z < 2*L by have := (hs z hz).2; omega)
  by_cases ha : a = 0
  · subst a
    by_cases he : b % 2 = 0
    · simp only [encode, if_pos rfl, if_pos he]
      refine ⟨?_, ?_, ?_⟩
      · change 0 < b/2+1 ∧ b/2+1 < L ∧ 0 < L
        omega
      · change weight (insert 1 s) + (HookPair.mixed (b/2+1) 0).required = n
        simp [weight, HookPair.required, h1] at hw ⊢
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨0,0,by omega,by decide⟩
        · exact hbase z hz
    · simp only [encode, if_pos rfl, if_neg he]
      refine ⟨?_, ?_, ?_⟩
      · change 0 < b/2+1 ∧ b/2+1 < L ∧ 0 < L
        omega
      · change weight (insert 2 s) + (HookPair.mixed (b/2+1) 0).required = n
        simp [weight, HookPair.required, h2] at hw ⊢
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨1,0,by omega,by decide⟩
        · exact hbase z hz
  · simp only [encode, if_neg ha]
    have h2' : 2 ∉ appendBit s 1 (b-a) := by
      unfold appendBit
      split <;> simp_all
    refine ⟨?_, ?_, ?_⟩
    · change 0 < (a-1)/2+1 ∧ (a-1)/2+1 < (b-1-(a-1)%2)/2+2 ∧ (b-1-(a-1)%2)/2+2 < L
      omega
    · change weight (appendBit (appendBit s 1 (b-a)) 2 (a-1)) + _ = n
      rw [weight_bit _ h2', weight_bit _ h1]
      dsimp [HookPair.required]
      omega
    · intro z hz
      change z ∈ appendBit (appendBit s 1 (b-a)) 2 (a-1) at hz
      simp only [appendBit] at hz
      split at hz <;> split at hz <;> simp_all only [Finset.mem_insert]
      all_goals rcases (show z = 2 ∨ z = 1 ∨ z ∈ s by tauto) with rfl | rfl | h
      all_goals first | exact hbase _ h | exact ⟨1,0,by omega,by decide⟩ | exact ⟨0,0,by omega,by decide⟩

private def decode (y : Finset ℕ × HookPair) : Finset ℕ × ℕ × ℕ :=
  let s := (y.1.erase 1).erase 2
  match y.2 with
  | .mixed i _ => (s, 0, 2*(i-1) + (if 2 ∈ y.1 then 1 else 0))
  | .horizontal i j =>
    let f := if 2 ∈ y.1 then 1 else 0
    let e := if 1 ∈ y.1 then 1 else 0
    (s, 2*(i-1)+1+f, 2*(j-2)+1+f+e)
  | .vertical _ _ => (s,0,0)

private theorem recovers (L n : ℕ) {x} (hx : x ∈ distinctPairs L n) : decode (encode x) = x := by
  rcases x with ⟨s,a,b⟩
  rcases hx with ⟨hab, _, hs, _⟩
  change a ≤ b at hab
  change ∀ z ∈ s, 3 ≤ z ∧ z + 2 ≤ L at hs
  have h1 : 1 ∉ s := fun h => by have := (hs 1 h).1; omega
  have h2 : 2 ∉ s := fun h => by have := (hs 2 h).1; omega
  have strip (y : Finset ℕ) (hy : ∀ z, z ≠ 1 → z ≠ 2 → (z ∈ y ↔ z ∈ s)) :
      (y.erase 1).erase 2 = s := by
    ext z
    by_cases h : z = 1 <;> by_cases h' : z = 2 <;> simp_all
  by_cases ha : a = 0
  · subst a
    by_cases he : b % 2 = 0 <;> simp [encode, decode, he, h1, h2, Finset.erase_insert, Finset.erase_eq_of_notMem] <;> omega
  · by_cases he : (b-a)%2 = 1 <;> by_cases hf : (a-1)%2 = 1
    all_goals simp [encode, ha, decode, appendBit, he, hf, h1, h2, Finset.erase_insert, Finset.erase_eq_of_notMem]
    all_goals first | omega | constructor <;> first | omega | apply strip; intros; simp_all

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_17571.main := by
  intro L n _
  apply Set.encard_le_encard_of_injOn (maps L n)
  intro x hx y hy h
  rw [← recovers L n hx, ← recovers L n hy, h]
