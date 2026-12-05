import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
/-! Two fixed repeated partners. The window and subset certificates specialize Window1052 from the merged 19423 branch. The partner split is due to @kennedygraham67-sketch. Agent: OpenResearch | Codex. Model: GPT-6.2 Astra low. -/
namespace FixedPartner1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
private def certA : List ℕ := [223, 7933, 19423, 70657, 63463, 131071, 155383, 262147, 524287, 1015423, 1048573, 2261023, 4194271, 8123383, 8662657, 16777183, 17325313, 33554167, 67108351, 116916223, 116917561, 277205023, 504208351, 536866807, 554410111, 636452863, 1073733343, 1073758207, 1108813087, 2079620083, 2147477503, 2147483647, 2744741821, 3741361951, 4295032831, 4484175847, 4930645087]
private def certB : List ℕ := [223, 7933, 19423, 4513793, 63463, 131071, 155383, 262147, 524287, 1015423, 1048573, 4194271, 8123383, 8662657, 16777183, 17325313, 18055171, 33554167, 67108351, 116916223, 116917561, 277205023, 536866807, 554410111, 636452863, 1073733343, 1073758207, 1108813087, 1155531007, 2079620083, 2147477503, 2147483647, 3741361951, 4295032831, 4930645087, 5091590143, 7482616927, 7482723967, 15454180087, 16110701317, 16636960663, 17180131327, 28983805951, 32210425063, 33273350167, 34360131583, 34360786951, 39444906847, 59860992511, 61816720351]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem window70657 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤4992000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([70657,63463,131071,155383,262147,524287,1015423,1048573,2261023,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,504208351,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,2744741821,3741361951,4295032831,4484175847,4930645087]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([70657,63463,131071,155383,262147,524287,1015423,1048573,2261023,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,504208351,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,2744741821,3741361951,4295032831,4484175847,4930645087]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [70657,63463,131071,155383,262147,524287,1015423,1048573,2261023,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,504208351,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,2744741821,3741361951,4295032831,4484175847,4930645087]
  let bases := slots ++ cands
  let testDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,43,47,53,59,67,71,73,79,89,97,103,107,113,127,131,157,163,167,229,233,251,281,373,389,521,839,983,991,1307,1697,1879,2017,2693,3079,6917,8941,9241,19379,20479]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ := [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463,70657,19423,1232641849,1372370911,7933,2079612151,1232653339,1039786243,503451979,560521981,154082659,223,1931772511,1811514409,935322433,504208129,233831779,226439329,116916001,58458781,34650409,29228833,14152249,15756511,4331329,1769059]
  have productTable : subsetProducts 2496000000 bases = oddProducts := by
    have h0 : subsetProducts 2496000000 [] = [1] := rfl
    have h1 : subsetProducts 2496000000 (certA.drop 36) = [1] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 2496000000 (certA.drop 35) = [1] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 2496000000 (certA.drop 34) = [1] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 2496000000 (certA.drop 33) = [1] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 2496000000 (certA.drop 32) = [1] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 2496000000 (certA.drop 31) = [1,2147483647] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 2496000000 (certA.drop 30) = [1,2147483647,2147477503] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 2496000000 (certA.drop 29) = [1,2147483647,2147477503,2079620083] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 2496000000 (certA.drop 28) = [1,2147483647,2147477503,2079620083,1108813087] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 2496000000 (certA.drop 27) = [1,2147483647,2147477503,2079620083,1108813087,1073758207] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 2496000000 (certA.drop 26) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 2496000000 (certA.drop 25) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 2496000000 (certA.drop 24) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 2496000000 (certA.drop 23) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 2496000000 (certA.drop 22) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 2496000000 (certA.drop 21) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 2496000000 (certA.drop 20) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 2496000000 (certA.drop 19) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 2496000000 (certA.drop 18) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 2496000000 (certA.drop 17) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 2496000000 (certA.drop 16) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 2496000000 (certA.drop 15) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 2496000000 (certA.drop 14) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 2496000000 (certA.drop 13) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h23]
      decide
    have h25 : subsetProducts 2496000000 (certA.drop 12) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h24]
      decide
    have h26 : subsetProducts 2496000000 (certA.drop 11) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h25]
      decide
    have h27 : subsetProducts 2496000000 (certA.drop 10) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h26]
      decide
    have h28 : subsetProducts 2496000000 (certA.drop 9) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h27]
      decide
    have h29 : subsetProducts 2496000000 (certA.drop 8) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h28]
      decide
    have h30 : subsetProducts 2496000000 (certA.drop 7) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h29]
      decide
    have h31 : subsetProducts 2496000000 (certA.drop 6) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h30]
      decide
    have h32 : subsetProducts 2496000000 (certA.drop 5) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h31]
      decide
    have h33 : subsetProducts 2496000000 (certA.drop 4) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h32]
      decide
    have h34 : subsetProducts 2496000000 (certA.drop 3) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463,70657] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h33]
      decide
    have h35 : subsetProducts 2496000000 (certA.drop 2) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463,70657,19423,1232641849,1372370911] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h34]
      decide
    have h36 : subsetProducts 2496000000 (certA.drop 1) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463,70657,19423,1232641849,1372370911,7933,2079612151,1232653339,1039786243,503451979,560521981,154082659] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h35]
      decide
    have h37 : subsetProducts 2496000000 (certA.drop 0) = [1,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,504208351,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,4194271,2261023,1048573,1015423,524287,262147,155383,131071,63463,70657,19423,1232641849,1372370911,7933,2079612151,1232653339,1039786243,503451979,560521981,154082659,223,1931772511,1811514409,935322433,504208129,233831779,226439329,116916001,58458781,34650409,29228833,14152249,15756511,4331329,1769059] := by
      simp only [certA, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h36]
      decide
    exact h37

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 36, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 4992000000 → p%3=1 →
      p ∈ cands ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 4992000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 36).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 2496000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<36 := by
    by_contra! h
    have hlarge : (2:ℕ)^35≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem exclude70657 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ, p∈({65537,70657}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (gap : ∀q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (ha : 48≤padicValNat 2 n) : False := by
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,2261023,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,504208351,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,2744741821,3741361951,4295032831,4484175847,4930645087]
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠70657) : ¬r^2∣n := by
    intro sq
    have h := (hS r).mpr ⟨pr,r2,sq⟩
    simp [rz,ry] at h
  have narrow (q : ℕ) (pr : q.Prime) (q2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (lt : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq lt).resolve_left q2
  have support (p : ℕ) (pm : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠70657) (ub : p≤4992000000) :
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) ∨ p∈opts := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have sq := simple p pr p2 pz py
    by_cases lo : p<49468
    · exact Or.inl (narrow p pr p2 dv sq lo)
    have odd : n.factorization p%2=1 := by
      have h := pr.factorization_pos_of_dvd nn dv
      have h' := mt (pr.pow_dvd_iff_le_factorization nn).mpr sq
      clear * - h h'
      omega
    have mem := pairWindowClosure (B:=4992000000) (70657::opts) hn known narrow simple (by decide) (by decide) (by simp) window70657 p pr dv odd (by omega) ub
    exact Or.inr ((List.mem_cons.mp mem).resolve_left py)
  have zsq := ((hS 65537).mp (by simp)).2.2
  have ysq := ((hS 70657).mp (by simp)).2.2
  have hp : Nat.Prime 70657 := (hS 70657 |>.mp (by simp)).1
  obtain ⟨X,sub,hi,lo,closed,unique⟩ := pairSimpleConstraints (y:=70657) (B:=4992000000) (floorNat:=10000201938373) opts hn
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using ha)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 65537) nn).mp zsq)
    hp ((hp.pow_dvd_iff_le_factorization nn).mp ysq) (by decide) (by decide) (by decide) (by decide)
    simple known (by decide) support (b:=1120149918995647039489/53519902109793039797213724672) (by norm_num [opts]) (by norm_num) (by norm_num)

  by_cases yes63463 : 63463 ∈ X
  · by_cases yes131071 : 131071 ∈ X
    · apply aboveWeightWindow X hi [63463,131071] _ (by decide) (by decide) (by decide)
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
    · have no131071 := yes131071
      by_cases yes155383 : 155383 ∈ X
      · apply aboveWeightWindow X hi [63463,155383] _ (by decide) (by decide) (by decide)
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl <;> assumption
      · have no155383 := yes155383
        by_cases yes262147 : 262147 ∈ X
        · by_cases yes524287 : 524287 ∈ X
          · apply aboveWeightWindow X hi [63463,262147,524287] _ (by decide) (by decide) (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            have no1015423 : 1015423 ∉ X := fun hp => unique hp yes63463 (by decide) (by norm_num : Nat.Prime 7933) (by decide) (by decide) (by decide) (by decide) (by decide)
            have no1048573 : 1048573 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
            by_cases yes2261023 : 2261023 ∈ X
            · have no4194271 : 4194271 ∉ X := fun hp => no131071 (closed hp (by decide : 131071∈opts) (by norm_num) (by decide))
              have no8123383 : 8123383 ∉ X := fun hp => no1015423 (closed hp (by decide : 1015423∈opts) (by norm_num) (by decide))
              by_cases yes8662657 : 8662657 ∈ X
              · have no16777183 : 16777183 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
                by_cases yes17325313 : 17325313 ∈ X
                · have no33554167 : 33554167 ∉ X := fun hp => no4194271 (closed hp (by decide : 4194271∈opts) (by norm_num) (by decide))
                  have no67108351 : 67108351 ∉ X := fun hp => no131071 (closed hp (by decide : 131071∈opts) (by norm_num) (by decide))
                  have no116916223 : 116916223 ∉ X := fun hp => unique hp yes8662657 (by decide) (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have no116917561 : 116917561 ∉ X := fun hp => unique hp yes8662657 (by decide) (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have no277205023 : 277205023 ∉ X := fun hp => unique hp yes17325313 (by decide) (by norm_num : Nat.Prime 8662657) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have no504208351 : 504208351 ∉ X := fun hp => unique hp yes8662657 (by decide) (by norm_num : Nat.Prime 223) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have no536866807 : 536866807 ∉ X := fun hp => no67108351 (closed hp (by decide : 67108351∈opts) (by norm_num) (by decide))
                  have no554410111 : 554410111 ∉ X := fun hp => unique hp yes8662657 (by decide) (by norm_num : Nat.Prime 19423) (by decide) (by decide) (by decide) (by decide) (by decide)
                  have no636452863 : 636452863 ∉ X := fun hp => unique hp yes8662657 (by decide) (by norm_num : Nat.Prime 19423) (by decide) (by decide) (by decide) (by decide) (by decide)
                  apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,524287,1015423,1048573,4194271,8123383,16777183,33554167,67108351,116916223,116917561,277205023,504208351,536866807,554410111,636452863] _ (by decide)
                  intro p hp
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                · have no17325313 := yes17325313
                  have no33554167 : 33554167 ∉ X := fun hp => no4194271 (closed hp (by decide : 4194271∈opts) (by norm_num) (by decide))
                  apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,524287,1015423,1048573,4194271,8123383,16777183,17325313,33554167] _ (by decide)
                  intro p hp
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
              · have no8662657 := yes8662657
                have no16777183 : 16777183 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
                apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183] _ (by decide)
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
            · have no2261023 := yes2261023
              have no4194271 : 4194271 ∉ X := fun hp => no131071 (closed hp (by decide : 131071∈opts) (by norm_num) (by decide))
              apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,524287,1015423,1048573,2261023,4194271] _ (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · have no262147 := yes262147
          by_cases yes524287 : 524287 ∈ X
          · have no1015423 : 1015423 ∉ X := fun hp => unique hp yes63463 (by decide) (by norm_num : Nat.Prime 7933) (by decide) (by decide) (by decide) (by decide) (by decide)
            apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,262147,1015423] _ (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [131071,155383,262147,524287] _ (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl <;> assumption
  · have no63463 := yes63463
    by_cases yes131071 : 131071 ∈ X
    · by_cases yes155383 : 155383 ∈ X
      · by_cases yes262147 : 262147 ∈ X
        · by_cases yes524287 : 524287 ∈ X
          · by_cases yes1015423 : 1015423 ∈ X
            · apply aboveWeightWindow X hi [131071,155383,262147,524287,1015423] _ (by decide) (by decide) (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
            · have no1015423 := yes1015423
              by_cases yes1048573 : 1048573 ∈ X
              · apply aboveWeightWindow X hi [131071,155383,262147,524287,1048573] _ (by decide) (by decide) (by decide)
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
              · have no1048573 := yes1048573
                by_cases yes2261023 : 2261023 ∈ X
                · apply aboveWeightWindow X hi [131071,155383,262147,524287,2261023] _ (by decide) (by decide) (by decide)
                  intro p hp
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
                · have no2261023 := yes2261023
                  by_cases yes4194271 : 4194271 ∈ X
                  · have no8123383 : 8123383 ∉ X := fun hp => no1015423 (closed hp (by decide : 1015423∈opts) (by norm_num) (by decide))
                    have no8662657 : 8662657 ∉ X := fun hp => unique hp yes155383 (by decide) (by norm_num : Nat.Prime 19423) (by decide) (by decide) (by decide) (by decide) (by decide)
                    by_cases yes16777183 : 16777183 ∈ X
                    · have no17325313 : 17325313 ∉ X := fun hp => no8662657 (closed hp (by decide : 8662657∈opts) (by norm_num) (by decide))
                      apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,1015423,1048573,2261023,8123383,8662657,17325313] _ (by decide)
                      intro p hp
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                    · have no16777183 := yes16777183
                      apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,1015423,1048573,2261023,8123383,8662657,16777183] _ (by decide)
                      intro p hp
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                  · have no4194271 := yes4194271
                    have no8123383 : 8123383 ∉ X := fun hp => no1015423 (closed hp (by decide : 1015423∈opts) (by norm_num) (by decide))
                    apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,1015423,1048573,2261023,4194271,8123383] _ (by decide)
                    intro p hp
                    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            by_cases yes1015423 : 1015423 ∈ X
            · have no1048573 : 1048573 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
              apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,524287,1048573] _ (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl <;> assumption
            · have no1015423 := yes1015423
              apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,524287,1015423] _ (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl <;> assumption
        · have no262147 := yes262147
          apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,262147] _ (by decide)
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl <;> assumption
      · have no155383 := yes155383
        apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,155383] _ (by decide)
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl <;> assumption
    · have no131071 := yes131071
      apply belowWeightWindow X opts sub (by decide) (by decide) 10000201938373 lo [63463,131071] _ (by decide)
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem window4513793 (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤64000000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([4513793,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,18055171,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,1155531007,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,32210425063,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([4513793,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,18055171,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,1155531007,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,32210425063,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [4513793,63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,18055171,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,1155531007,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,32210425063,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  let bases := slots ++ cands
  let testDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,103,107,109,113,127,131,157,167,181,199,229,233,241,281,293,373,383,401,439,479,761,839,991,1697,1879,2017,2089,2693,3079,3623,3911,4789,6917,8941,9241,19379,20479,21647,24733,27823,28201,30241,33773,69383,90841,115831]

  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts : List ℕ := [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,4513793,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,4026303133,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,1006575839,4331329,1769059]
  have productTable : subsetProducts 32000000000 bases = oddProducts := by
    have h0 : subsetProducts 32000000000 [] = [1] := rfl
    have h1 : subsetProducts 32000000000 (certB.drop 49) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h0]
      decide
    have h2 : subsetProducts 32000000000 (certB.drop 48) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h1]
      decide
    have h3 : subsetProducts 32000000000 (certB.drop 47) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h2]
      decide
    have h4 : subsetProducts 32000000000 (certB.drop 46) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h3]
      decide
    have h5 : subsetProducts 32000000000 (certB.drop 45) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h4]
      decide
    have h6 : subsetProducts 32000000000 (certB.drop 44) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h5]
      decide
    have h7 : subsetProducts 32000000000 (certB.drop 43) = [1] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h6]
      decide
    have h8 : subsetProducts 32000000000 (certB.drop 42) = [1,28983805951] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h7]
      decide
    have h9 : subsetProducts 32000000000 (certB.drop 41) = [1,28983805951,17180131327] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h8]
      decide
    have h10 : subsetProducts 32000000000 (certB.drop 40) = [1,28983805951,17180131327,16636960663] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h9]
      decide
    have h11 : subsetProducts 32000000000 (certB.drop 39) = [1,28983805951,17180131327,16636960663,16110701317] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h10]
      decide
    have h12 : subsetProducts 32000000000 (certB.drop 38) = [1,28983805951,17180131327,16636960663,16110701317,15454180087] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h11]
      decide
    have h13 : subsetProducts 32000000000 (certB.drop 37) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h12]
      decide
    have h14 : subsetProducts 32000000000 (certB.drop 36) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h13]
      decide
    have h15 : subsetProducts 32000000000 (certB.drop 35) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h14]
      decide
    have h16 : subsetProducts 32000000000 (certB.drop 34) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h15]
      decide
    have h17 : subsetProducts 32000000000 (certB.drop 33) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h16]
      decide
    have h18 : subsetProducts 32000000000 (certB.drop 32) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h17]
      decide
    have h19 : subsetProducts 32000000000 (certB.drop 31) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h18]
      decide
    have h20 : subsetProducts 32000000000 (certB.drop 30) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h19]
      decide
    have h21 : subsetProducts 32000000000 (certB.drop 29) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h20]
      decide
    have h22 : subsetProducts 32000000000 (certB.drop 28) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h21]
      decide
    have h23 : subsetProducts 32000000000 (certB.drop 27) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h22]
      decide
    have h24 : subsetProducts 32000000000 (certB.drop 26) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h23]
      decide
    have h25 : subsetProducts 32000000000 (certB.drop 25) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h24]
      decide
    have h26 : subsetProducts 32000000000 (certB.drop 24) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h25]
      decide
    have h27 : subsetProducts 32000000000 (certB.drop 23) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h26]
      decide
    have h28 : subsetProducts 32000000000 (certB.drop 22) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h27]
      decide
    have h29 : subsetProducts 32000000000 (certB.drop 21) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h28]
      decide
    have h30 : subsetProducts 32000000000 (certB.drop 20) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h29]
      decide
    have h31 : subsetProducts 32000000000 (certB.drop 19) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h30]
      decide
    have h32 : subsetProducts 32000000000 (certB.drop 18) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h31]
      decide
    have h33 : subsetProducts 32000000000 (certB.drop 17) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h32]
      decide
    have h34 : subsetProducts 32000000000 (certB.drop 16) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h33]
      decide
    have h35 : subsetProducts 32000000000 (certB.drop 15) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h34]
      decide
    have h36 : subsetProducts 32000000000 (certB.drop 14) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h35]
      decide
    have h37 : subsetProducts 32000000000 (certB.drop 13) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h36]
      decide
    have h38 : subsetProducts 32000000000 (certB.drop 12) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h37]
      decide
    have h39 : subsetProducts 32000000000 (certB.drop 11) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h38]
      decide
    have h40 : subsetProducts 32000000000 (certB.drop 10) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h39]
      decide
    have h41 : subsetProducts 32000000000 (certB.drop 9) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h40]
      decide
    have h42 : subsetProducts 32000000000 (certB.drop 8) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h41]
      decide
    have h43 : subsetProducts 32000000000 (certB.drop 7) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h42]
      decide
    have h44 : subsetProducts 32000000000 (certB.drop 6) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h43]
      decide
    have h45 : subsetProducts 32000000000 (certB.drop 5) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h44]
      decide
    have h46 : subsetProducts 32000000000 (certB.drop 4) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h45]
      decide
    have h47 : subsetProducts 32000000000 (certB.drop 3) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,4513793] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h46]
      decide
    have h48 : subsetProducts 32000000000 (certB.drop 2) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,4513793,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h47]
      decide
    have h49 : subsetProducts 32000000000 (certB.drop 1) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,4513793,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h48]
      decide
    have h50 : subsetProducts 32000000000 (certB.drop 0) = [1,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1155531007,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,18055171,17325313,16777183,8662657,8123383,4194271,1048573,1015423,524287,262147,155383,131071,20366205193,63463,16636635061,9861071329,8318158873,4513793,19423,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,154082659,223,26072616103,26072317729,14965162273,7482579241,4026303133,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,34650409,29228833,14152249,1006575839,4331329,1769059] := by
      simp only [certB, List.drop_succ_cons, List.drop_zero] at *
      rw [subCons,h49]
      decide
    exact h50

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 36, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 64000000000 → p%3=1 →
      p ∈ cands ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 64000000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 36).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 32000000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<36 := by
    by_contra! h
    have hlarge : (2:ℕ)^35≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem exclude4513793 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ, p∈({65537,4513793}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (gap : ∀q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (ha : 48≤padicValNat 2 n) : False := by
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,18055171,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,1155531007,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,32210425063,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠4513793) : ¬r^2∣n := by
    intro sq
    have h := (hS r).mpr ⟨pr,r2,sq⟩
    simp [rz,ry] at h
  have narrow (q : ℕ) (pr : q.Prime) (q2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (lt : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq lt).resolve_left q2
  have support (p : ℕ) (pm : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠4513793) (ub : p≤64000000000) :
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) ∨ p∈opts := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have sq := simple p pr p2 pz py
    by_cases lo : p<49468
    · exact Or.inl (narrow p pr p2 dv sq lo)
    have odd : n.factorization p%2=1 := by
      have h := pr.factorization_pos_of_dvd nn dv
      have h' := mt (pr.pow_dvd_iff_le_factorization nn).mpr sq
      clear * - h h'
      omega
    have mem := pairWindowClosure (B:=64000000000) (4513793::opts) hn known narrow simple (by decide) (by decide) (by simp) window4513793 p pr dv odd (by omega) ub
    exact Or.inr ((List.mem_cons.mp mem).resolve_left py)
  have zsq := ((hS 65537).mp (by simp)).2.2
  have ysq := ((hS 4513793).mp (by simp)).2.2
  have hp : Nat.Prime 4513793 := (hS 4513793 |>.mp (by simp)).1
  obtain ⟨X,sub,hi,lo,closed,unique⟩ := pairSimpleConstraints (y:=4513793) (B:=64000000000) (floorNat:=10000202125575) opts hn
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using ha)
    ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 65537) nn).mp zsq)
    hp ((hp.pow_dvd_iff_le_factorization nn).mp ysq) (by decide) (by decide) (by decide) (by decide)
    simple known (by decide) support (b:=6748683920186178923282433/2800268322227417926761063745847296) (by norm_num [opts]) (by norm_num) (by norm_num)

  by_cases yes63463 : 63463 ∈ X
  · by_cases yes131071 : 131071 ∈ X
    · apply aboveWeightWindow X hi [63463,131071] _ (by decide) (by decide) (by decide)
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
    · have no131071 := yes131071
      by_cases yes155383 : 155383 ∈ X
      · apply aboveWeightWindow X hi [63463,155383] _ (by decide) (by decide) (by decide)
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl <;> assumption
      · have no155383 := yes155383
        by_cases yes262147 : 262147 ∈ X
        · by_cases yes524287 : 524287 ∈ X
          · apply aboveWeightWindow X hi [63463,262147,524287] _ (by decide) (by decide) (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            have no1015423 : 1015423 ∉ X := fun hp => unique hp yes63463 (by decide) (by norm_num : Nat.Prime 7933) (by decide) (by decide) (by decide) (by decide) (by decide)
            have no1048573 : 1048573 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
            have no4194271 : 4194271 ∉ X := fun hp => no131071 (closed hp (by decide : 131071∈opts) (by norm_num) (by decide))
            apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [131071,155383,524287,1015423,1048573,4194271] _ (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · have no262147 := yes262147
          by_cases yes524287 : 524287 ∈ X
          · have no1015423 : 1015423 ∉ X := fun hp => unique hp yes63463 (by decide) (by norm_num : Nat.Prime 7933) (by decide) (by decide) (by decide) (by decide) (by decide)
            apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [131071,155383,262147,1015423] _ (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [131071,155383,262147,524287] _ (by decide)
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl <;> assumption
  · have no63463 := yes63463
    by_cases yes131071 : 131071 ∈ X
    · by_cases yes155383 : 155383 ∈ X
      · by_cases yes262147 : 262147 ∈ X
        · by_cases yes524287 : 524287 ∈ X
          · by_cases yes1015423 : 1015423 ∈ X
            · apply aboveWeightWindow X hi [131071,155383,262147,524287,1015423] _ (by decide) (by decide) (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
            · have no1015423 := yes1015423
              by_cases yes1048573 : 1048573 ∈ X
              · apply aboveWeightWindow X hi [131071,155383,262147,524287,1048573] _ (by decide) (by decide) (by decide)
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
              · have no1048573 := yes1048573
                by_cases yes4194271 : 4194271 ∈ X
                · have no8123383 : 8123383 ∉ X := fun hp => no1015423 (closed hp (by decide : 1015423∈opts) (by norm_num) (by decide))
                  have no8662657 : 8662657 ∉ X := fun hp => unique hp yes155383 (by decide) (by norm_num : Nat.Prime 19423) (by decide) (by decide) (by decide) (by decide) (by decide)
                  by_cases yes16777183 : 16777183 ∈ X
                  · have no17325313 : 17325313 ∉ X := fun hp => no8662657 (closed hp (by decide : 8662657∈opts) (by norm_num) (by decide))
                    by_cases yes18055171 : 18055171 ∈ X
                    · by_cases yes33554167 : 33554167 ∈ X
                      · have no67108351 : 67108351 ∉ X := fun hp => unique hp yes4194271 (by decide) (by norm_num : Nat.Prime 131071) (by decide) (by decide) (by decide) (by decide) (by decide)
                        apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,1015423,1048573,8123383,8662657,17325313,67108351] _ (by decide)
                        intro p hp
                        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                      · have no33554167 := yes33554167
                        apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,1015423,1048573,8123383,8662657,17325313,33554167] _ (by decide)
                        intro p hp
                        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                    · have no18055171 := yes18055171
                      apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,1015423,1048573,8123383,8662657,17325313,18055171] _ (by decide)
                      intro p hp
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                  · have no16777183 := yes16777183
                    have no17325313 : 17325313 ∉ X := fun hp => no8662657 (closed hp (by decide : 8662657∈opts) (by norm_num) (by decide))
                    apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,1015423,1048573,8123383,8662657,16777183,17325313] _ (by decide)
                    intro p hp
                    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                · have no4194271 := yes4194271
                  have no8123383 : 8123383 ∉ X := fun hp => no1015423 (closed hp (by decide : 1015423∈opts) (by norm_num) (by decide))
                  apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,1015423,1048573,4194271,8123383] _ (by decide)
                  intro p hp
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
          · have no524287 := yes524287
            by_cases yes1015423 : 1015423 ∈ X
            · have no1048573 : 1048573 ∉ X := fun hp => no524287 (closed hp (by decide : 524287∈opts) (by norm_num) (by decide))
              apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,524287,1048573] _ (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl <;> assumption
            · have no1015423 := yes1015423
              apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,524287,1015423] _ (by decide)
              intro p hp
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
              rcases hp with rfl|rfl|rfl <;> assumption
        · have no262147 := yes262147
          apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,262147] _ (by decide)
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl <;> assumption
      · have no155383 := yes155383
        apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,155383] _ (by decide)
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl <;> assumption
    · have no131071 := yes131071
      apply belowWeightWindow X opts sub (by decide) (by decide) 10000202125575 lo [63463,131071] _ (by decide)
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
end FixedPartner1052
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n y hn hs hk hg hN hc ha hphase hd hyl hyu hyr hyne he h8191 hl ht cases
  rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact (FixedPartner1052.exclude70657 hn hs hk hg ha).elim
  · exact (FixedPartner1052.exclude4513793 hn hs hk hg ha).elim
