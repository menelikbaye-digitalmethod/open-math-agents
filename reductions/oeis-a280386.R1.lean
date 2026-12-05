import OMAStatements.S_oeis_a280386

namespace OMA.R_oeis_a280386_R1
open OMA.S_oeis_a280386

/- Apply Fermat's two-square theorem to the remainder after subtracting
a strict partition number. The finite certificates below give all three
witnesses for each of the first 191 integers. -/
private theorem liftRep (n k : ℕ) (le : strictPartitionNumber k ≤ n)
    (good : ∀ q ∈ (n-strictPartitionNumber k).primeFactors, q%4=3 →
      Even (padicValNat q (n-strictPartitionNumber k))) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=n := by
  obtain ⟨x,y,eqn⟩ := Nat.eq_sq_add_sq_iff.mpr good
  exact ⟨x,y,k,by omega⟩

private theorem byParts (n : ℕ) : strictPartitionNumber n =
    ((Finset.Icc 1 n).powerset.filter (fun b => b.val.sum=n)).card := by
  unfold strictPartitionNumber
  apply Finset.card_bij (fun a ha => (⟨a.parts,(Finset.mem_filter.mp ha).2⟩ : Finset ℕ))
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,a.parts_sum⟩
    intro x hx
    exact Finset.mem_Icc.mpr ⟨a.parts_pos hx,Nat.Partition.le_of_mem_parts hx⟩
  · intro a ha b hb eqn
    exact Nat.Partition.ext (congrArg Finset.val eqn)
  · intro b hb
    obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hb
    let a : Nat.Partition n := ⟨b.val,fun {_} hx => (Finset.mem_Icc.mp (Finset.mem_powerset.mp mem hx)).1,sm⟩
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.nodup⟩,rfl⟩

private theorem value0 : strictPartitionNumber 0 = 1 := by rw [byParts]; decide +kernel
private theorem value1 : strictPartitionNumber 1 = 1 := by rw [byParts]; decide +kernel
private theorem value2 : strictPartitionNumber 2 = 1 := by rw [byParts]; decide +kernel
private theorem value3 : strictPartitionNumber 3 = 2 := by rw [byParts]; decide +kernel
private theorem value4 : strictPartitionNumber 4 = 2 := by rw [byParts]; decide +kernel
private theorem value5 : strictPartitionNumber 5 = 3 := by rw [byParts]; decide +kernel
private theorem value6 : strictPartitionNumber 6 = 4 := by rw [byParts]; decide +kernel
private theorem value7 : strictPartitionNumber 7 = 5 := by rw [byParts]; decide +kernel
private theorem value8 : strictPartitionNumber 8 = 6 := by rw [byParts]; decide +kernel
private theorem value9 : strictPartitionNumber 9 = 8 := by rw [byParts]; decide +kernel

private theorem values (j : ℕ) (hj : j < 10) :
    strictPartitionNumber j = ([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD j 0 := by
  interval_cases j
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5
  · exact value6
  · exact value7
  · exact value8
  · exact value9

private theorem block0 (j : Fin 32) (nonzero : 0 < 0+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=0+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,1,0), (1,1,0), (1,1,3), (0,2,0), (1,2,0), (1,2,3), (1,2,5), (2,2,0), (0,3,0), (1,3,0), (1,3,3), (1,3,5), (2,3,0), (2,3,3), (2,3,5), (0,4,0), (1,4,0), (3,3,0), (3,3,3), (2,4,0), (2,4,3), (2,4,5), (2,4,6), (2,4,7), (0,5,0), (1,5,0), (1,5,3), (1,5,5), (2,5,0), (2,5,3)]
  have cert : ∀ t : Fin 32, 0 < 0+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 0+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem block1 (j : Fin 32) (nonzero : 0 < 32+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=32+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(2,5,5), (4,4,0), (4,4,3), (3,5,0), (3,5,3), (0,6,0), (1,6,0), (1,6,3), (1,6,5), (2,6,0), (4,5,0), (4,5,3), (4,5,5), (4,5,6), (3,6,0), (3,6,3), (3,6,5), (3,6,6), (0,7,0), (1,7,0), (1,7,3), (4,6,0), (2,7,0), (2,7,3), (2,7,5), (2,7,6), (2,7,7), (3,7,0), (3,7,3), (3,7,5), (5,6,0), (5,6,3)]
  have cert : ∀ t : Fin 32, 0 < 32+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 32+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem block2 (j : Fin 32) (nonzero : 0 < 64+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=64+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(5,6,5), (0,8,0), (1,8,0), (1,8,3), (1,8,5), (2,8,0), (2,8,3), (2,8,5), (2,8,6), (6,6,0), (3,8,0), (5,7,0), (5,7,3), (5,7,5), (5,7,6), (5,7,7), (5,7,8), (4,8,0), (0,9,0), (1,9,0), (1,9,3), (1,9,5), (2,9,0), (2,9,3), (2,9,5), (2,9,6), (5,8,0), (3,9,0), (3,9,3), (3,9,5), (3,9,6), (3,9,7)]
  have cert : ∀ t : Fin 32, 0 < 64+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 64+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem block3 (j : Fin 32) (nonzero : 0 < 96+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=96+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(3,9,8), (5,8,9), (4,9,0), (7,7,0), (7,7,3), (0,10,0), (1,10,0), (1,10,3), (1,10,5), (2,10,0), (2,10,3), (5,9,0), (5,9,3), (5,9,5), (3,10,0), (3,10,3), (3,10,5), (3,10,6), (7,8,0), (7,8,3), (7,8,5), (4,10,0), (6,9,0), (6,9,3), (6,9,5), (6,9,6), (0,11,0), (1,11,0), (1,11,3), (1,11,5), (2,11,0), (2,11,3)]
  have cert : ∀ t : Fin 32, 0 < 96+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 96+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem block4 (j : Fin 32) (nonzero : 0 < 128+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=128+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(2,11,5), (8,8,0), (8,8,3), (3,11,0), (3,11,3), (3,11,5), (3,11,6), (3,11,7), (3,11,8), (6,10,0), (4,11,0), (4,11,3), (4,11,5), (4,11,6), (4,11,7), (4,11,8), (6,10,9), (0,12,0), (1,12,0), (5,11,0), (5,11,3), (2,12,0), (7,10,0), (7,10,3), (7,10,5), (7,10,6), (3,12,0), (3,12,3), (3,12,5), (3,12,6), (6,11,0), (6,11,3)]
  have cert : ∀ t : Fin 32, 0 < 128+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 128+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem block5 (j : Fin 32) (nonzero : 0 < 160+j.val) :
    ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=160+j.val := by
  let table : List (ℕ × ℕ × ℕ) := [(6,11,5), (4,12,0), (4,12,3), (9,9,0), (9,9,3), (8,10,0), (8,10,3), (8,10,5), (8,10,6), (8,10,7), (0,13,0), (1,13,0), (1,13,3), (1,13,5), (2,13,0), (2,13,3), (2,13,5), (2,13,6), (2,13,7), (3,13,0), (3,13,3), (6,12,0), (9,10,0), (9,10,3), (9,10,5), (9,10,6), (4,13,0), (4,13,3), (4,13,5), (4,13,6), (4,13,7), (4,13,8)]
  have cert : ∀ t : Fin 32, 0 < 160+t.val → let w := table.getD t.val (0,0,0)
      w.2.2 < 10 ∧ w.1^2+w.2.1^2+([1, 1, 1, 2, 2, 3, 4, 5, 6, 8] : List ℕ).getD w.2.2 0 = 160+t.val := by decide +kernel
  let w := table.getD j.val (0,0,0)
  exact ⟨w.1,w.2.1,w.2.2,by rw [values _ (cert j nonzero).1]; exact (cert j nonzero).2⟩

private theorem small (n : ℕ) (pos : 0<n) (lt : n<192) : ∃ x y k : ℕ, x^2+y^2+strictPartitionNumber k=n := by
  let t : Fin 32 := ⟨n%32,by omega⟩
  have eqn : n=32*(n/32)+t.val := by dsimp [t]; omega
  generalize h : n/32=b at eqn
  have hb : b<6 := by omega
  interval_cases b <;> rw [eqn] at pos ⊢
  · exact block0 t pos
  · exact block1 t pos
  · exact block2 t pos
  · exact block3 t pos
  · exact block4 t pos
  · exact block5 t pos

/-- For remaining even inputs, find a strict partition number whose remainder passes the two-square criterion. -/
def H1 : Prop := ∀ n : ℕ, 192 ≤ n → n%2=0 →
  (∀ k : ℕ, k<10 → ∃ q ∈ (n-strictPartitionNumber k).primeFactors,
    q%4=3 ∧ ¬ Even (padicValNat q (n-strictPartitionNumber k))) →
  ∃ k : ℕ, strictPartitionNumber k ≤ n ∧ ∀ q ∈ (n-strictPartitionNumber k).primeFactors,
    q%4=3 → Even (padicValNat q (n-strictPartitionNumber k))

/-- For remaining odd inputs, find a strict partition number whose remainder passes the two-square criterion. -/
def H2 : Prop := ∀ n : ℕ, 192 ≤ n → n%2=1 →
  (∀ k : ℕ, k<10 → ∃ q ∈ (n-strictPartitionNumber k).primeFactors,
    q%4=3 ∧ ¬ Even (padicValNat q (n-strictPartitionNumber k))) →
  ∃ k : ℕ, strictPartitionNumber k ≤ n ∧ ∀ q ∈ (n-strictPartitionNumber k).primeFactors,
    q%4=3 → Even (padicValNat q (n-strictPartitionNumber k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280386.main := by
  intro h1 h2 n pos
  by_cases sm : n<192
  · exact small _ pos sm
  by_cases hit : ∃ k : ℕ, k<10 ∧ ∀ q ∈ (n-strictPartitionNumber k).primeFactors,
      q%4=3 → Even (padicValNat q (n-strictPartitionNumber k))
  · obtain ⟨k,hk,good⟩ := hit
    refine liftRep n k ?_ good
    rw [values _ hk]
    interval_cases k <;> exact le_trans (by decide) (by omega : 192 ≤ n)
  · push Not at hit
    rcases Nat.mod_two_eq_zero_or_one n with parity|parity
    · obtain ⟨k,le,good⟩ := h1 n (by omega) parity hit
      exact liftRep n k le good
    · obtain ⟨k,le,good⟩ := h2 n (by omega) parity hit
      exact liftRep n k le good

end OMA.R_oeis_a280386_R1
