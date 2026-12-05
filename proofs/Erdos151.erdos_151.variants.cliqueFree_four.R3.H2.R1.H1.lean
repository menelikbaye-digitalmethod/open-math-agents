import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1
import Mathlib

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H1
-- Credit: @tameraktasTU
-- Combines upstream proofs for H(n) in {9,10,11}, R(3,12) >= 53, and H(n) = 12 (n >= 53).

namespace Part9to11
namespace Erdos151Research.ThresholdNine
open SimpleGraph
theorem independent_at_threshold (n : ℕ) (F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3) :
    ∃ T, F.IsNIndepSet (Erdos151.H n) T := by
  let sizes : Set ℕ := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ T, G.IsNIndepSet k T}
  have zero : 0 ∈ sizes := fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have limited : sizes ⊆ Set.Iic n := by
    intro k hk
    obtain ⟨T,hT⟩ := hk F tf
    simpa [hT.card_eq] using Finset.card_le_univ T
  have member : Erdos151.H n ∈ sizes := (show sizes.Nonempty from ⟨0,zero⟩).csSup_mem ((Set.finite_Iic n).subset limited)
  exact member F tf
theorem bound_of_hitting (n : ℕ) (G F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3)
    (hit : ∀ Q, G.IsBigMaximalClique Q → ∃ x ∈ Q, ∃ y ∈ Q, F.Adj x y) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨T,chosen⟩ := independent_at_threshold n F tf
  have cover : G.IsCliqueTransversal Tᶜ := by
    intro Q maximal
    obtain ⟨x,hx,y,hy,edge⟩ := hit Q maximal
    by_cases xT : x ∈ T
    · exact ⟨y,hy,Finset.mem_compl.mpr (fun yT => chosen.isIndepSet xT yT edge.ne edge)⟩
    · exact ⟨x,hx,Finset.mem_compl.mpr xT⟩
  exact csInf_le' ⟨Tᶜ,cover,by rw [Finset.card_compl,Fintype.card_fin,chosen.card_eq]⟩
end Erdos151Research.ThresholdNine
namespace Erdos151Local.Link7
def pairs : Array (Fin 7 × Fin 7) := #[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]
def triples : Array (Fin 7 × Fin 7 × Fin 7) := #[(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]
def triMasks : Array Nat := #[67, 133, 265, 529, 1057, 2054, 4106, 8210, 16418, 32780, 65556, 131108, 262168, 524328, 1048624, 2240, 4416, 8768, 17472, 33152, 66176, 132224, 262912, 525568, 1050112, 38912, 75776, 149504, 274432, 544768, 1073152, 360448, 688128, 1245184, 1835008]
def redMasks : Array Nat := #[0, 0, 0, 1, 0, 2, 64, 67, 0, 4, 128, 133, 2048, 2054, 2240, 2247, 0, 8, 256, 265, 4096, 4106, 4416, 4427, 32768, 32780, 33152, 33165, 38912, 38926, 39360, 39375, 0, 16, 512, 529, 8192, 8210, 8768, 8787, 65536, 65556, 66176, 66197, 75776, 75798, 76480, 76503, 262144, 262168, 262912, 262937, 274432, 274458, 275264, 275291, 360448, 360476, 361344, 361373, 374784, 374814, 375744, 375775, 0, 32, 1024, 1057, 16384, 16418, 17472, 17507, 131072, 131108, 132224, 132261, 149504, 149542, 150720, 150759, 524288, 524328, 525568, 525609, 544768, 544810, 546112, 546155, 688128, 688172, 689536, 689581, 710656, 710702, 712128, 712175, 1048576, 1048624, 1050112, 1050161, 1073152, 1073202, 1074752, 1074803, 1245184, 1245236, 1246848, 1246901, 1271808, 1271862, 1273536, 1273591, 1835008, 1835064, 1836800, 1836857, 1863680, 1863738, 1865536, 1865595, 2064384, 2064444, 2066304, 2066365, 2095104, 2095166, 2097088, 2097151]
inductive Certificate where
  | triangle (index : Nat)
  | witness (vertices : Nat)
  | edge (index : Nat) (yes no : Certificate)
  | color (index : Nat) (yes no : Certificate)
def subsetB (s t : Nat) : Bool := s &&& t == s
def check (tree : Certificate) (edges nonedges reds blues : Nat) : Bool :=
  match tree with
  | .triangle j => decide (j < 35) && subsetB triMasks[j]! edges
  | .witness c => decide (c < 128) && subsetB redMasks[c]! (nonedges ||| blues) &&
      subsetB redMasks[127 ^^^ c]! (nonedges ||| reds)
  | .edge i yes no => check yes (edges ||| 2^i) nonedges reds blues &&
      check no edges (nonedges ||| 2^i) reds blues
  | .color i yes no => check yes edges nonedges (reds ||| 2^i) blues &&
      check no edges nonedges reds (blues ||| 2^i)
def Holds (s : Nat) (f : Nat → Bool) (b : Bool) : Prop :=
  ∀ i, s.testBit i = true → f i = b
private theorem subset_sound {s t : Nat} (h : subsetB s t = true) {i : Nat}
    (hi : s.testBit i = true) : t.testBit i = true := by
  have e : s &&& t = s := by simpa [subsetB] using h
  have := congrArg (fun n : Nat => n.testBit i) e
  simpa [hi] using this
private theorem hold_or {s : Nat} {f : Nat → Bool} {b : Bool} (h : Holds s f b)
    (i : Nat) (hi : f i = b) : Holds (s ||| 2^i) f b := by
  intro j hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  obtain hj | hj := hj
  · exact h j hj
  · have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
    simpa [← hij] using hi
def Good (g red : Nat → Bool) (c : Nat) : Prop :=
  (∀ i, redMasks[c]!.testBit i = true → g i = true → red i = false) ∧
  (∀ i, redMasks[127 ^^^ c]!.testBit i = true → g i = true → red i = true)
def TriangleFree (g : Nat → Bool) : Prop :=
  ∀ j : Fin 35, ¬ Holds triMasks[j.val]! g true
private theorem check_sound (tree : Certificate) (g red : Nat → Bool)
    (ht : TriangleFree g) (edges nonedges reds blues : Nat)
    (hp : Holds edges g true) (ha : Holds nonedges g false)
    (hr : Holds reds red true) (hb : Holds blues red false)
    (h : check tree edges nonedges reds blues = true) :
    ∃ c : Fin 128, Good g red c.val := by
  induction tree generalizing edges nonedges reds blues with
  | triangle j =>
    obtain ⟨hj, hsub⟩ := Bool.and_eq_true_iff.mp h
    apply False.elim (ht ⟨j, of_decide_eq_true hj⟩ ?_)
    intro i hi
    exact hp i (subset_sound hsub hi)
  | witness c =>
    obtain ⟨h1, hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hpairs⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨⟨c, of_decide_eq_true hc⟩, ?_, ?_⟩
    · intro i hm hg
      have hi := subset_sound hpairs hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (fun h0 => by simp [ha i h0] at hg) (hb i)
    · intro i hm hg
      have hi := subset_sound hn hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (fun h0 => by simp [ha i h0] at hg) (hr i)
  | edge i yes no y n =>
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp h
    cases e : g i with
    | false => exact n _ _ _ _ hp (hold_or ha i e) hr hb hn
    | true => exact y _ _ _ _ (hold_or hp i e) ha hr hb hy
  | color i yes no y n =>
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp h
    cases e : red i with
    | false => exact n _ _ _ _ hp ha hr (hold_or hb i e) hn
    | true => exact y _ _ _ _ hp ha (hold_or hr i e) hb hy
private def n2 : Certificate := (.triangle 5)
private def n3 : Certificate := (.triangle 2)
private def n4 : Certificate := (.triangle 6)
private def n5 : Certificate := (.triangle 9)
private def n6 : Certificate := (.triangle 3)
private def n7 : Certificate := (.triangle 7)
private def n8 : Certificate := (.triangle 10)
private def n9 : Certificate := (.triangle 12)
private def n10 : Certificate := (.triangle 4)
private def n11 : Certificate := (.triangle 8)
private def n12 : Certificate := (.triangle 11)
private def n13 : Certificate := (.witness 62)
private def n18 : Certificate := (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 5 n13 (.witness 65)))))
private def n24 : Certificate := (.witness 78)
private def n28 : Certificate := (.color 18 n24 (.color 19 (.witness 33) (.witness 94)))
private def n29 : Certificate := (.witness 49)
private def n30 : Certificate := (.color 18 (.color 19 (.witness 33) (.witness 94)) n29)
private def n35 : Certificate := (.triangle 24)
private def n36 : Certificate := (.triangle 30)
private def n37 : Certificate := (.witness 30)
private def n38 : Certificate := (.witness 97)
private def n39 : Certificate := (.color 20 (.witness 30) (.witness 97))
private def n43 : Certificate := (.edge 14 n36 (.color 17 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94))))
private def n44 : Certificate := (.triangle 33)
private def n47 : Certificate := (.color 18 (.witness 65) n39)
private def n48 : Certificate := (.color 18 n39 n13)
private def n50 : Certificate := (.edge 16 (.edge 17 n44 (.color 14 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94)))) (.color 9 n47 n48))
private def n56 : Certificate := (.edge 16 (.edge 17 n44 (.color 10 (.color 19 (.witness 33) n39) (.color 19 n39 (.witness 94)))) (.color 13 n47 n48))
private def n65 : Certificate := (.edge 12 n4 (.edge 15 n5 (.edge 4 (.edge 9 n6 (.edge 13 n7 (.edge 16 n8 (.edge 18 n9 (.edge 5 n18 n13))))) (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 3 n28 n30)))) (.edge 20 (.edge 9 (.edge 10 n35 (.edge 13 n43 n50)) (.edge 13 (.edge 14 n36 n56) (.color 16 n47 n48))) n37)))))
private def n70 : Certificate := (.color 18 n24 (.color 20 (.witness 17) (.witness 110)))
private def n71 : Certificate := (.color 18 (.color 20 (.witness 17) (.witness 110)) n29)
private def n76 : Certificate := (.triangle 23)
private def n77 : Certificate := (.triangle 29)
private def n78 : Certificate := (.witness 46)
private def n79 : Certificate := (.witness 81)
private def n80 : Certificate := (.color 19 (.witness 46) (.witness 81))
private def n82 : Certificate := (.edge 14 n77 (.color 17 n80 n80))
private def n83 : Certificate := (.triangle 32)
private def n86 : Certificate := (.color 18 (.witness 65) n80)
private def n87 : Certificate := (.color 18 n80 n13)
private def n89 : Certificate := (.edge 15 (.edge 17 n83 (.color 14 n80 n80)) (.color 8 n86 n87))
private def n95 : Certificate := (.edge 15 (.edge 17 n83 (.color 10 n80 n80)) (.color 12 n86 n87))
private def n104 : Certificate := (.edge 9 n6 (.edge 13 n7 (.edge 16 n8 (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.color 4 n70 n71)))) (.edge 19 (.edge 8 (.edge 10 n76 (.edge 12 n82 n89)) (.edge 12 (.edge 14 n77 n95) (.color 15 n86 n87))) n78)))))
private def n105 : Certificate := (.triangle 22)
private def n106 : Certificate := (.triangle 28)
private def n107 : Certificate := (.color 18 (.witness 78) (.witness 49))
private def n109 : Certificate := (.edge 13 n106 (.color 16 n107 n107))
private def n110 : Certificate := (.triangle 31)
private def n114 : Certificate := (.edge 15 (.edge 16 n110 (.color 13 n107 n107)) (.color 8 n107 n107))
private def n120 : Certificate := (.edge 15 (.edge 16 n110 (.color 9 n107 n107)) (.color 12 n107 n107))
private def n129 : Certificate := (.triangle 34)
private def n138 : Certificate := (.color 2 (.witness 102) (.witness 25))
private def n145 : Certificate := (.edge 13 n106 (.edge 14 n77 (.edge 15 (.edge 16 n110 (.color 2 (.color 15 (.witness 102) (.color 17 (.witness 17) (.witness 110))) (.color 15 (.color 17 (.witness 17) (.witness 110)) (.witness 25)))) (.color 0 (.color 1 (.witness 24) n138) (.color 1 n138 (.witness 103))))))
private def n148 : Certificate := (.color 1 (.witness 106) (.witness 21))
private def n152 : Certificate := (.witness 28)
private def n153 : Certificate := (.witness 99)
private def n154 : Certificate := (.color 0 (.witness 28) (.witness 99))
private def n155 : Certificate := (.edge 15 (.edge 16 n110 (.edge 17 n83 (.color 0 n148 n148))) n154)
private def n161 : Certificate := (.color 0 (.witness 108) (.witness 19))
private def n163 : Certificate := (.edge 16 n110 (.edge 17 n83 n161))
private def n164 : Certificate := (.witness 26)
private def n165 : Certificate := (.witness 101)
private def n166 : Certificate := (.color 1 (.witness 26) (.witness 101))
private def n168 : Certificate := (.edge 15 n163 (.color 0 n166 n166))
private def n171 : Certificate := (.color 15 (.witness 97) (.witness 30))
private def n175 : Certificate := (.witness 86)
private def n178 : Certificate := (.witness 41)
private def n182 : Certificate := (.witness 40)
private def n183 : Certificate := (.color 2 (.witness 86) (.witness 41))
private def n185 : Certificate := (.witness 87)
private def n190 : Certificate := (.edge 12 n106 (.edge 14 n36 (.edge 16 (.edge 15 n110 (.color 2 (.color 16 n175 (.color 17 (.witness 33) (.witness 94))) (.color 16 (.color 17 (.witness 33) (.witness 94)) n178))) (.color 0 (.color 1 n182 n183) (.color 1 n183 n185)))))
private def n193 : Certificate := (.color 1 (.witness 90) (.witness 37))
private def n199 : Certificate := (.color 0 (.witness 44) (.witness 83))
private def n200 : Certificate := (.edge 16 (.edge 15 n110 (.edge 17 n44 (.color 0 n193 n193))) n199)
private def n205 : Certificate := (.color 18 (.witness 14) (.witness 113))
private def n211 : Certificate := (.witness 92)
private def n212 : Certificate := (.witness 35)
private def n215 : Certificate := (.edge 14 n36 (.edge 17 n44 (.color 0 n211 n212)))
private def n216 : Certificate := (.color 8 (.witness 97) (.witness 30))
private def n217 : Certificate := (.color 0 n216 n216)
private def n218 : Certificate := (.edge 20 n215 n217)
private def n220 : Certificate := (.color 13 n79 n78)
private def n224 : Certificate := (.color 16 (.witness 81) (.witness 46))
private def n229 : Certificate := (.color 2 (.color 16 (.witness 65) n13) (.color 16 (.witness 65) n13))
private def n232 : Certificate := (.witness 54)
private def n233 : Certificate := (.witness 73)
private def n234 : Certificate := (.color 2 (.witness 54) (.witness 73))
private def n241 : Certificate := (.edge 12 n77 (.edge 13 n36 (.edge 17 (.edge 15 n83 n229) (.color 0 (.color 1 (.witness 72) n234) (.color 1 n234 (.witness 55))))))
private def n242 : Certificate := (.witness 58)
private def n243 : Certificate := (.witness 69)
private def n244 : Certificate := (.color 1 (.witness 58) (.witness 69))
private def n250 : Certificate := (.color 0 (.witness 76) (.witness 51))
private def n251 : Certificate := (.edge 17 (.edge 15 n83 (.edge 16 n44 (.color 0 n244 n244))) n250)
private def n254 : Certificate := (.color 19 (.witness 14) (.witness 113))
private def n255 : Certificate := (.color 15 n38 n254)
private def n256 : Certificate := (.color 15 n254 n37)
private def n260 : Certificate := (.witness 60)
private def n261 : Certificate := (.witness 67)
private def n264 : Certificate := (.edge 13 n36 (.edge 16 n44 (.color 0 n260 n261)))
private def n265 : Certificate := (.edge 20 n264 n217)
private def n267 : Certificate := (.witness 74)
private def n269 : Certificate := (.color 13 n267 (.color 14 n29 n24))
private def n270 : Certificate := (.witness 53)
private def n271 : Certificate := (.color 13 (.color 14 n29 n24) n270)
private def n275 : Certificate := (.color 17 (.witness 49) (.witness 78))
private def n278 : Certificate := (.color 20 (.witness 14) (.witness 113))
private def n285 : Certificate := (.color 13 (.color 16 (.witness 81) n278) (.color 16 n278 (.witness 46)))
private def n290 : Certificate := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 17 n12 (.edge 18 (.edge 8 (.edge 9 n105 (.edge 12 n109 n114)) (.edge 12 (.edge 13 n106 n120) (.color 15 n107 n107))) (.witness 49))))) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 12 n145 n155))) (.edge 12 (.edge 13 n106 (.edge 14 n77 n168)) n171))) (.edge 9 (.edge 8 n105 (.edge 20 (.edge 10 n35 (.edge 13 n190 n200)) (.color 12 (.color 15 n38 n205) (.color 15 n205 n37)))) (.edge 13 (.edge 12 n106 (.edge 16 (.edge 15 n110 n218) (.color 1 n220 n220))) n224))) (.edge 19 (.edge 10 (.edge 8 n76 (.edge 20 (.edge 9 n35 (.edge 14 n241 n251)) (.color 12 n255 n256))) (.edge 14 (.edge 12 n77 (.edge 17 (.edge 15 n83 n265) (.color 1 n269 n271))) n275)) (.edge 20 (.edge 9 (.edge 10 n35 (.color 14 (.color 17 n29 n278) (.color 17 n278 n24))) n285) (.witness 14)))))
private def n295 : Certificate := (.triangle 13)
private def n299 : Certificate := (.color 16 n175 (.color 20 (.witness 9) (.witness 118)))
private def n300 : Certificate := (.color 16 (.color 20 (.witness 9) (.witness 118)) n178)
private def n305 : Certificate := (.triangle 21)
private def n306 : Certificate := (.triangle 27)
private def n307 : Certificate := (.color 17 (.witness 54) (.witness 73))
private def n308 : Certificate := (.edge 14 n306 n307)
private def n311 : Certificate := (.color 16 (.witness 65) n307)
private def n312 : Certificate := (.color 16 n307 n13)
private def n314 : Certificate := (.edge 15 (.edge 19 n83 (.color 14 n307 n307)) (.color 7 n311 n312))
private def n320 : Certificate := (.edge 15 (.edge 19 n83 (.color 10 n307 n307)) (.color 11 n311 n312))
private def n329 : Certificate := (.edge 9 n6 (.edge 13 n7 (.edge 18 n9 (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 19 n295 (.color 4 n299 n300)))) (.edge 17 (.edge 7 (.edge 10 n305 (.edge 11 n308 n314)) (.edge 11 (.edge 14 n306 n320) (.color 15 n311 n312))) n232)))))
private def n330 : Certificate := (.triangle 20)
private def n331 : Certificate := (.triangle 26)
private def n332 : Certificate := (.color 16 (.witness 86) (.witness 41))
private def n333 : Certificate := (.edge 13 n331 n332)
private def n337 : Certificate := (.edge 15 (.edge 18 n110 (.color 13 n332 n332)) (.color 7 n332 n332))
private def n343 : Certificate := (.edge 15 (.edge 18 n110 (.color 9 n332 n332)) (.color 11 n332 n332))
private def n356 : Certificate := (.edge 18 n110 (.color 3 (.color 15 (.witness 102) (.color 19 (.witness 9) (.witness 118))) (.color 15 (.color 19 (.witness 9) (.witness 118)) (.witness 25))))
private def n357 : Certificate := (.color 3 (.witness 102) (.witness 25))
private def n363 : Certificate := (.edge 13 n331 (.edge 14 n306 (.edge 15 n356 (.color 0 (.color 1 (.witness 24) n357) (.color 1 n357 (.witness 103))))))
private def n364 : Certificate := (.witness 114)
private def n365 : Certificate := (.witness 13)
private def n366 : Certificate := (.color 1 (.witness 114) (.witness 13))
private def n370 : Certificate := (.edge 15 (.edge 18 n110 (.edge 19 n83 (.color 0 n366 n366))) n154)
private def n379 : Certificate := (.edge 15 (.edge 18 n110 (.edge 19 n83 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n166 n166))
private def n386 : Certificate := (.witness 48)
private def n387 : Certificate := (.color 3 (.witness 78) (.witness 49))
private def n389 : Certificate := (.witness 79)
private def n394 : Certificate := (.edge 11 n331 (.edge 14 n36 (.edge 18 (.edge 15 n110 (.color 3 n28 n30)) (.color 0 (.color 1 n386 n387) (.color 1 n387 n389)))))
private def n399 : Certificate := (.color 0 (.witness 52) (.witness 75))
private def n400 : Certificate := (.edge 18 (.edge 15 n110 (.edge 19 n129 (.color 0 n193 n193))) n399)
private def n405 : Certificate := (.color 16 (.witness 22) (.witness 105))
private def n413 : Certificate := (.color 7 (.witness 97) (.witness 30))
private def n414 : Certificate := (.color 0 n413 n413)
private def n415 : Certificate := (.edge 20 (.edge 14 n36 (.edge 19 n129 (.color 0 n211 n212))) n414)
private def n417 : Certificate := (.color 13 (.witness 73) (.witness 54))
private def n418 : Certificate := (.color 1 n417 n417)
private def n421 : Certificate := (.color 18 (.witness 73) (.witness 54))
private def n426 : Certificate := (.color 18 (.witness 65) (.witness 62))
private def n429 : Certificate := (.witness 80)
private def n430 : Certificate := (.color 3 (.witness 46) (.witness 81))
private def n432 : Certificate := (.witness 47)
private def n437 : Certificate := (.edge 11 n306 (.edge 13 n36 (.edge 19 (.edge 15 n83 (.color 3 n426 n426)) (.color 0 (.color 1 n429 n430) (.color 1 n430 n432)))))
private def n440 : Certificate := (.witness 84)
private def n441 : Certificate := (.witness 43)
private def n442 : Certificate := (.color 0 (.witness 84) (.witness 43))
private def n443 : Certificate := (.edge 19 (.edge 15 n83 (.edge 18 n129 (.color 0 n244 n244))) n442)
private def n447 : Certificate := (.color 15 n38 (.color 17 (.witness 22) (.witness 105)))
private def n448 : Certificate := (.color 15 (.color 17 (.witness 22) (.witness 105)) n37)
private def n452 : Certificate := (.edge 18 n129 (.color 0 n260 n261))
private def n454 : Certificate := (.edge 20 (.edge 13 n36 n452) n414)
private def n456 : Certificate := (.witness 82)
private def n457 : Certificate := (.color 14 (.witness 41) (.witness 86))
private def n459 : Certificate := (.witness 45)
private def n461 : Certificate := (.color 1 (.color 13 n456 n457) (.color 13 n457 n459))
private def n464 : Certificate := (.color 19 (.witness 41) (.witness 86))
private def n468 : Certificate := (.color 20 (.witness 22) (.witness 105))
private def n480 : Certificate := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 19 n295 (.edge 16 (.edge 7 (.edge 9 n330 (.edge 11 n333 n337)) (.edge 11 (.edge 13 n331 n343) (.color 15 n332 n332))) (.witness 41))))) (.edge 16 (.edge 17 (.edge 20 n44 (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 11 n363 n370))) (.edge 11 (.edge 13 n331 (.edge 14 n306 n379)) n171))) (.edge 9 (.edge 7 n330 (.edge 20 (.edge 10 n35 (.edge 13 n394 n400)) (.color 11 (.color 15 n38 n405) (.color 15 n405 n37)))) (.edge 13 (.edge 11 n331 (.edge 18 (.edge 15 n110 n415) n418)) (.color 16 n421 n421)))) (.edge 17 (.edge 10 (.edge 7 n305 (.edge 20 (.edge 9 n35 (.edge 14 n437 n443)) (.color 11 n447 n448))) (.edge 14 (.edge 11 n306 (.edge 19 (.edge 15 n83 n454) n461)) (.color 17 n464 n464))) (.edge 20 (.edge 9 (.edge 10 n35 (.color 14 (.color 19 n178 n468) (.color 19 n468 n175))) (.color 13 (.color 18 n233 n468) (.color 18 n468 n232))) (.witness 22)))))
private def n484 : Certificate := (.triangle 14)
private def n485 : Certificate := (.triangle 19)
private def n486 : Certificate := (.triangle 25)
private def n487 : Certificate := (.color 15 (.witness 102) (.witness 25))
private def n488 : Certificate := (.edge 12 n486 n487)
private def n492 : Certificate := (.edge 16 (.edge 18 n110 (.color 12 n487 n487)) (.color 7 n487 n487))
private def n498 : Certificate := (.edge 16 (.edge 18 n110 (.color 8 n487 n487)) (.color 11 n487 n487))
private def n507 : Certificate := (.color 4 (.witness 86) (.witness 41))
private def n513 : Certificate := (.edge 12 n486 (.edge 14 n306 (.edge 16 (.edge 18 n110 (.color 4 n299 n300)) (.color 0 (.color 1 n182 n507) (.color 1 n507 n185)))))
private def n516 : Certificate := (.edge 16 (.edge 18 n110 (.edge 20 n44 (.color 0 n366 n366))) n199)
private def n524 : Certificate := (.color 1 (.witness 42) (.witness 85))
private def n526 : Certificate := (.edge 16 (.edge 18 n110 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n524 n524))
private def n534 : Certificate := (.color 4 (.witness 78) (.witness 49))
private def n540 : Certificate := (.edge 11 n486 (.edge 14 n77 (.edge 18 (.edge 16 n110 (.color 4 n70 n71)) (.color 0 (.color 1 n386 n534) (.color 1 n534 n389)))))
private def n543 : Certificate := (.edge 18 (.edge 16 n110 (.edge 20 n129 (.color 0 n148 n148))) n399)
private def n548 : Certificate := (.color 15 (.witness 38) (.witness 89))
private def n554 : Certificate := (.color 7 (.witness 81) (.witness 46))
private def n555 : Certificate := (.color 0 n554 n554)
private def n556 : Certificate := (.edge 19 (.edge 14 n77 (.edge 20 n129 n161)) n555)
private def n558 : Certificate := (.color 12 (.witness 73) (.witness 54))
private def n567 : Certificate := (.witness 96)
private def n568 : Certificate := (.color 4 (.witness 30) (.witness 97))
private def n570 : Certificate := (.witness 31)
private def n575 : Certificate := (.edge 11 n306 (.edge 12 n77 (.edge 20 (.edge 16 n44 n426) (.color 0 (.color 1 n567 n568) (.color 1 n568 n570)))))
private def n577 : Certificate := (.witness 100)
private def n578 : Certificate := (.witness 27)
private def n579 : Certificate := (.color 0 (.witness 100) (.witness 27))
private def n580 : Certificate := (.edge 20 (.edge 16 n44 (.edge 18 n129 (.color 0 n244 n244))) n579)
private def n583 : Certificate := (.color 17 (.witness 38) (.witness 89))
private def n584 : Certificate := (.color 16 n79 n583)
private def n585 : Certificate := (.color 16 n583 n78)
private def n586 : Certificate := (.color 11 (.color 16 (.witness 81) n583) (.color 16 n583 (.witness 46)))
private def n589 : Certificate := (.edge 16 n44 n452)
private def n590 : Certificate := (.witness 98)
private def n591 : Certificate := (.witness 29)
private def n592 : Certificate := (.color 1 (.witness 98) (.witness 29))
private def n594 : Certificate := (.edge 20 n589 (.color 0 n592 n592))
private def n599 : Certificate := (.color 20 (.witness 25) (.witness 102))
private def n605 : Certificate := (.color 19 (.witness 38) (.witness 89))
private def n615 : Certificate := (.edge 5 (.edge 10 n10 (.edge 14 n11 (.edge 20 n484 (.edge 15 (.edge 7 (.edge 8 n485 (.edge 11 n488 n492)) (.edge 11 (.edge 12 n486 n498) n487)) (.witness 25))))) (.edge 15 (.edge 17 (.edge 19 n83 (.edge 7 (.edge 8 n485 (.edge 10 n305 (.edge 11 n513 n516))) (.edge 11 (.edge 12 n486 (.edge 14 n306 n526)) (.color 15 n224 n224)))) (.edge 8 (.edge 7 n485 (.edge 19 (.edge 10 n76 (.edge 12 n540 n543)) (.color 11 n548 n548))) (.edge 12 (.edge 11 n486 (.edge 18 (.edge 16 n110 n556) (.color 1 n558 n558))) (.color 15 n421 n421)))) (.edge 17 (.edge 10 (.edge 7 n305 (.edge 19 (.edge 8 n76 (.edge 14 n575 n580)) n586)) (.edge 14 (.edge 11 n306 (.edge 19 (.edge 12 n77 n594) (.color 7 n584 n585))) (.color 17 (.color 19 (.witness 38) n599) (.color 19 n599 (.witness 89))))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 14 n605 n605)) (.color 12 (.color 18 n233 n605) (.color 18 n605 n232))) (.witness 38)))))
private def n619 : Certificate := (.color 5 (.witness 54) (.witness 73))
private def n625 : Certificate := (.edge 12 n486 (.edge 13 n331 (.edge 17 (.edge 19 n83 n332) (.color 0 (.color 1 (.witness 72) n619) (.color 1 n619 (.witness 55))))))
private def n627 : Certificate := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 n366 n366))) n250)
private def n632 : Certificate := (.color 1 (.witness 74) (.witness 53))
private def n634 : Certificate := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n632 n632))
private def n637 : Certificate := (.witness 70)
private def n639 : Certificate := (.witness 57)
private def n646 : Certificate := (.color 5 (.witness 46) (.witness 81))
private def n652 : Certificate := (.edge 11 n486 (.edge 13 n106 (.edge 19 (.edge 17 n83 n107) (.color 0 (.color 1 n429 n646) (.color 1 n646 n432)))))
private def n654 : Certificate := (.edge 19 (.edge 17 n83 (.edge 20 n129 (.color 0 n148 n148))) n442)
private def n657 : Certificate := (.color 15 (.witness 70) (.witness 57))
private def n662 : Certificate := (.color 1 (.witness 82) (.witness 45))
private def n664 : Certificate := (.edge 19 (.edge 17 n83 (.edge 20 n129 n161)) (.color 0 n662 n662))
private def n669 : Certificate := (.color 18 n637 n464)
private def n670 : Certificate := (.color 18 n464 n639)
private def n676 : Certificate := (.color 5 (.witness 30) (.witness 97))
private def n682 : Certificate := (.edge 11 n331 (.edge 12 n106 (.edge 20 (.edge 17 n44 n107) (.color 0 (.color 1 n567 n676) (.color 1 n676 n570)))))
private def n684 : Certificate := (.edge 20 (.edge 17 n44 (.edge 19 n129 (.color 0 n193 n193))) n579)
private def n687 : Certificate := (.color 16 (.witness 70) (.witness 57))
private def n691 : Certificate := (.edge 17 n44 (.edge 19 n129 (.color 0 n211 n212)))
private def n692 : Certificate := (.edge 20 n691 (.color 0 n592 n592))
private def n697 : Certificate := (.color 18 n637 n599)
private def n698 : Certificate := (.color 18 n599 n639)
private def n702 : Certificate := (.color 18 (.witness 70) (.witness 57))
private def n705 : Certificate := (.color 12 n702 n702)
private def n710 : Certificate := (.edge 14 n11 (.edge 15 (.edge 16 (.edge 18 n110 (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 11 n625 n627))) (.edge 11 (.edge 12 n486 (.edge 13 n331 n634)) (.color 15 (.color 16 n637 n275) (.color 16 n275 n639))))) (.edge 8 (.edge 7 n485 (.edge 18 (.edge 9 n105 (.edge 12 n652 n654)) (.color 11 n657 n657))) (.edge 12 (.edge 11 n486 (.edge 18 (.edge 13 n106 n664) (.color 7 n657 n657))) (.color 15 (.color 18 n637 n464) (.color 18 n464 n639))))) (.edge 16 (.edge 9 (.edge 7 n330 (.edge 18 (.edge 8 n105 (.edge 13 n682 n684)) (.color 11 n687 n687))) (.edge 13 (.edge 11 n331 (.edge 18 (.edge 12 n106 n692) (.color 7 n687 n687))) (.color 16 (.color 18 n637 n599) (.color 18 n599 n639)))) (.edge 18 (.edge 8 (.edge 9 n105 (.color 13 n702 n702)) n705) n639))))
private def n722 : Certificate := (.edge 10 n305 (.edge 11 (.edge 12 n486 (.edge 13 n331 (.color 1 (.color 11 n364 (.color 14 (.witness 9) (.witness 118))) (.color 11 (.color 14 (.witness 9) (.witness 118)) n365)))) (.color 0 (.witness 12) (.witness 115))))
private def n725 : Certificate := (.color 11 (.witness 113) (.witness 14))
private def n727 : Certificate := (.edge 13 n331 (.color 1 n725 n725))
private def n734 : Certificate := (.color 7 (.witness 113) (.witness 14))
private def n739 : Certificate := (.edge 12 (.edge 19 n77 (.edge 13 (.edge 20 n36 (.color 0 n734 n734)) (.color 1 n558 n558))) n418)
private def n745 : Certificate := (.color 8 (.witness 73) (.witness 54))
private def n749 : Certificate := (.color 9 (.witness 73) (.witness 54))
private def n751 : Certificate := (.edge 8 (.edge 19 n76 (.edge 9 (.edge 20 n35 (.color 1 n725 n725)) (.color 0 n745 n745))) (.color 0 n749 n749))
private def n762 : Certificate := (.edge 14 (.edge 12 n77 (.edge 20 (.edge 9 n35 n418) n171)) (.color 0 (.color 9 (.witness 76) (.color 10 n29 n24)) (.color 9 (.color 10 n29 n24) (.witness 51))))
private def n764 : Certificate := (.color 14 n29 n278)
private def n765 : Certificate := (.color 14 n278 n24)
private def n775 : Certificate := (.edge 11 n486 (.edge 18 (.edge 9 n105 (.color 13 n107 n107)) n29))
private def n777 : Certificate := (.color 8 (.witness 105) (.witness 22))
private def n778 : Certificate := (.color 0 n777 n777)
private def n779 : Certificate := (.edge 20 n129 n778)
private def n781 : Certificate := (.color 11 (.witness 49) (.witness 78))
private def n782 : Certificate := (.color 1 n781 n781)
private def n784 : Certificate := (.edge 13 (.edge 14 (.edge 20 n36 n778) n782) n399)
private def n789 : Certificate := (.color 12 (.witness 105) (.witness 22))
private def n791 : Certificate := (.edge 20 n129 (.color 1 n789 n789))
private def n793 : Certificate := (.color 7 (.witness 49) (.witness 78))
private def n794 : Certificate := (.color 0 n793 n793)
private def n796 : Certificate := (.edge 9 (.edge 10 (.edge 20 n35 (.color 1 n789 n789)) n794) n250)
private def n800 : Certificate := (.color 13 n233 n468)
private def n801 : Certificate := (.color 13 n468 n232)
private def n813 : Certificate := (.edge 13 (.edge 18 n106 (.edge 20 (.edge 9 n35 (.edge 14 n36 n250)) n734)) (.edge 9 (.edge 20 n35 (.color 1 n789 n789)) n555))
private def n815 : Certificate := (.color 14 n178 n468)
private def n816 : Certificate := (.color 14 n468 n175)
private def n821 : Certificate := (.color 12 (.witness 41) (.witness 86))
private def n824 : Certificate := (.edge 18 n106 (.edge 14 (.edge 20 n36 (.color 0 n734 n734)) (.color 1 n821 n821)))
private def n836 : Certificate := (.color 11 (.witness 81) (.witness 46))
private def n839 : Certificate := (.edge 13 n36 (.edge 9 (.edge 10 n35 (.edge 8 (.edge 18 n105 n399) (.color 1 (.color 11 n456 n457) (.color 11 n457 n459)))) (.color 1 n836 n836)))
private def n842 : Certificate := (.color 8 (.witness 41) (.witness 86))
private def n845 : Certificate := (.edge 18 n105 (.edge 10 (.edge 20 n35 (.color 1 n725 n725)) (.color 0 n842 n842)))
private def n849 : Certificate := (.color 0 (.color 9 n440 (.color 10 n178 n175)) (.color 9 (.color 10 n178 n175) n441))
private def n856 : Certificate := (.edge 12 n106 (.edge 20 (.edge 10 n35 n461) n171))
private def n857 : Certificate := (.color 9 (.witness 81) (.witness 46))
private def n858 : Certificate := (.color 0 n857 n857)
private def n869 : Certificate := (.edge 16 (.edge 18 n110 (.edge 17 (.edge 19 n83 (.edge 20 n44 (.edge 7 (.edge 8 n485 (.edge 9 n330 n722)) (.edge 11 (.edge 12 n486 n727) (.witness 14))))) (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 11 (.edge 12 n486 n417) (.edge 14 n739 n250)))) (.edge 11 (.edge 12 n486 (.edge 13 n331 (.edge 10 n751 n399))) (.edge 10 (.edge 19 (.edge 8 n76 n762) (.color 10 n764 n765)) (.color 14 n29 n24)))))) (.edge 19 (.edge 17 n83 (.edge 8 (.edge 10 n76 (.edge 7 n485 (.edge 12 (.edge 14 n77 n775) (.edge 18 n779 n784)))) (.edge 12 (.edge 14 n77 (.edge 11 n486 (.edge 18 n791 n796))) (.edge 20 (.edge 18 n129 (.color 9 n800 n801)) (.witness 22))))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 (.edge 12 (.edge 11 n486 n813) (.color 10 n815 n816))) (.edge 11 (.edge 12 n486 n457) (.edge 13 (.edge 12 n824 n461) n199)))) (.edge 11 (.edge 12 n486 (.edge 14 (.edge 17 n306 (.edge 20 n839 n777)) (.edge 9 (.edge 8 n845 n849) n442))) (.edge 9 (.edge 18 (.edge 8 n105 (.edge 13 n856 n858)) (.color 9 (.color 13 n79 n278) (.color 13 n278 n78))) n220)))))
private def n872 : Certificate := (.edge 11 n331 (.edge 18 (.edge 8 n105 (.color 12 n107 n107)) n29))
private def n875 : Certificate := (.color 9 (.witness 89) (.witness 38))
private def n880 : Certificate := (.edge 19 n129 (.color 0 (.color 8 (.witness 36) n875) (.color 8 n875 (.witness 91))))
private def n883 : Certificate := (.edge 12 (.edge 14 (.edge 19 n77 (.color 0 (.color 8 (.witness 36) n875) (.color 8 n875 (.witness 91)))) n782) n399)
private def n888 : Certificate := (.edge 14 n36 n821)
private def n897 : Certificate := (.edge 11 (.edge 14 (.edge 17 n306 (.color 0 (.color 7 (.witness 36) n875) (.color 7 n875 (.witness 91)))) (.color 1 (.color 11 n456 n821) (.color 11 n821 n459))) n199)
private def n901 : Certificate := (.color 14 (.witness 57) (.witness 70))
private def n902 : Certificate := (.edge 17 n306 n901)
private def n903 : Certificate := (.witness 66)
private def n905 : Certificate := (.witness 61)
private def n907 : Certificate := (.color 1 (.color 12 n903 n901) (.color 12 n901 n905))
private def n915 : Certificate := (.color 13 (.witness 89) (.witness 38))
private def n920 : Certificate := (.edge 19 n129 (.color 1 (.color 12 (.witness 34) n915) (.color 12 n915 (.witness 93))))
private def n923 : Certificate := (.edge 8 (.edge 10 (.edge 19 n76 (.color 1 (.color 12 (.witness 34) n915) (.color 12 n915 (.witness 93)))) n794) n250)
private def n935 : Certificate := (.edge 7 (.edge 10 (.edge 17 n305 (.color 1 (.color 11 (.witness 34) n915) (.color 11 n915 (.witness 93)))) (.color 0 (.color 7 n440 n842) (.color 7 n842 n441))) n442)
private def n938 : Certificate := (.color 10 (.witness 57) (.witness 70))
private def n939 : Certificate := (.edge 17 n305 n938)
private def n944 : Certificate := (.color 0 (.color 8 (.witness 68) n938) (.color 8 n938 (.witness 59)))
private def n956 : Certificate := (.edge 7 n305 (.edge 8 n76 (.edge 14 (.edge 11 n306 (.color 1 (.color 12 (.witness 65) n13) (.color 12 (.witness 65) n13))) (.color 0 (.witness 68) (.witness 59)))))
private def n958 : Certificate := (.edge 14 (.edge 11 n306 n907) n639)
private def n979 : Certificate := (.color 8 (.color 12 (.witness 105) (.color 19 (.witness 6) (.witness 121))) (.color 12 (.color 19 (.witness 6) (.witness 121)) (.witness 22)))
private def n987 : Certificate := (.edge 11 n306 (.edge 12 (.edge 19 n77 (.edge 13 (.edge 18 n106 (.color 0 n734 n734)) n199)) n414))
private def n999 : Certificate := (.color 10 (.witness 25) (.witness 102))
private def n1004 : Certificate := (.edge 14 n77 (.edge 13 (.edge 18 n106 (.edge 11 (.edge 16 n331 (.color 0 (.color 7 (.witness 68) n938) (.color 7 n938 (.witness 59)))) n250)) (.color 0 (.color 7 n577 n999) (.color 7 n999 n578))))
private def n1007 : Certificate := (.color 7 (.color 11 n38 n405) (.color 11 n405 n37))
private def n1012 : Certificate := (.edge 18 n106 n901)
private def n1019 : Certificate := (.color 13 (.witness 25) (.witness 102))
private def n1022 : Certificate := (.color 1 (.color 11 (.witness 98) n1019) (.color 11 n1019 (.witness 29)))
private def n1023 : Certificate := (.edge 14 (.edge 17 n306 (.color 0 (.color 7 (.witness 20) n777) (.color 7 n777 (.witness 107)))) n1022)
private def n1026 : Certificate := (.color 14 (.witness 25) (.witness 102))
private def n1032 : Certificate := (.edge 14 (.edge 19 n77 (.color 0 n734 n734)) (.color 1 (.color 12 n590 n1019) (.color 12 n1019 n591)))
private def n1034 : Certificate := (.color 12 n590 n1026)
private def n1035 : Certificate := (.color 12 n1026 n591)
private def n1045 : Certificate := (.edge 14 n77 (.color 0 (.color 8 n577 n999) (.color 8 n999 n578)))
private def n1052 : Certificate := (.edge 11 (.edge 13 (.edge 16 n331 (.edge 14 (.edge 17 n306 n778) n442)) n586) n217)
private def n1061 : Certificate := (.edge 13 (.edge 16 n331 (.edge 14 (.edge 17 n306 (.color 0 (.witness 20) (.witness 107))) n1022)) (.color 1 (.color 11 n590 n1026) (.color 11 n1026 n591)))
private def n1069 : Certificate := (.edge 11 (.edge 17 n306 (.edge 13 (.edge 16 n331 n778) n399)) n217)
private def n1076 : Certificate := (.color 9 (.witness 68) n938)
private def n1077 : Certificate := (.color 9 n938 (.witness 59))
private def n1079 : Certificate := (.edge 14 (.edge 17 n306 n789) (.color 0 n1076 n1077))
private def n1081 : Certificate := (.color 11 (.witness 97) (.witness 30))
private def n1085 : Certificate := (.edge 19 n77 (.color 0 n875 n875))
private def n1086 : Certificate := (.color 1 n1081 n1081)
private def n1091 : Certificate := (.color 12 (.witness 97) (.witness 30))
private def n1095 : Certificate := (.edge 20 (.edge 9 (.edge 10 n35 (.edge 16 (.edge 17 n44 (.edge 7 n330 (.edge 13 (.edge 14 n36 n872) (.edge 18 n880 n883)))) (.edge 18 (.edge 19 n129 (.edge 8 n105 (.edge 13 n888 n897))) (.edge 14 (.edge 13 n36 (.edge 11 n902 n907)) (.witness 57))))) (.edge 13 (.edge 14 n36 (.edge 16 (.edge 17 n44 (.edge 11 n331 (.edge 18 n920 n923))) (.edge 18 (.edge 19 n129 (.edge 12 n106 n935)) (.edge 10 (.edge 7 n939 n944) (.witness 57))))) (.edge 17 (.edge 16 n44 (.edge 19 (.edge 18 n129 (.edge 10 n956 n958)) (.color 7 (.color 11 n79 n583) (.color 11 n583 n78)))) (.edge 19 (.edge 18 n129 (.color 8 (.color 12 n233 n605) (.color 12 n605 n232))) (.witness 38))))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 17 n305 n979) n901)) (.edge 17 (.edge 10 n305 (.edge 14 n987 n705)) n789))) (.edge 10 (.edge 17 n305 (.edge 19 (.edge 8 n76 (.edge 12 n1004 n1007)) n915)) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 n1012 n1023)) n1026) (.edge 12 (.edge 13 (.edge 18 n106 n1032) (.color 1 n1034 n1035)) n154)))) (.edge 8 (.edge 18 (.edge 9 n105 (.edge 12 (.edge 13 n106 (.edge 19 n1045 n586)) (.edge 10 (.edge 19 n76 n1052) (.edge 11 n1061 n154)))) (.edge 19 (.edge 10 n76 (.edge 14 (.edge 12 n77 n1069) (.color 11 n687 n687))) n725)) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 (.edge 18 n106 n1079) n1081)) (.edge 14 (.edge 17 n306 (.edge 12 n1085 n1086)) n579)) n1091))))
private def n1102 : Certificate := (.triangle 15)
private def n1103 : Certificate := (.triangle 16)
private def n1107 : Certificate := (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.color 6 (.witness 121) (.witness 6)))) (.witness 6))
private def n1112 : Certificate := (.color 13 n903 n905)
private def n1118 : Certificate := (.color 13 n903 n901)
private def n1119 : Certificate := (.color 13 n901 n905)
private def n1121 : Certificate := (.edge 12 (.edge 19 n77 (.color 5 n901 n901)) (.color 11 n1118 n1119))
private def n1130 : Certificate := (.edge 16 n330 (.edge 18 n105 (.edge 4 n6 (.edge 10 (.edge 17 n305 (.edge 19 n76 (.edge 20 n35 (.edge 5 n10 n1107)))) (.edge 6 (.edge 11 n1102 (.edge 12 (.triangle 16) (.color 6 n1112 n1112))) (.edge 14 (.edge 11 (.edge 17 n306 n1121) (.color 12 n1118 n1119)) (.witness 57)))))))
private def n1132 : Certificate := (.color 13 (.witness 89) (.color 14 (.witness 34) (.witness 93)))
private def n1133 : Certificate := (.color 13 (.color 14 (.witness 34) (.witness 93)) (.witness 38))
private def n1140 : Certificate := (.edge 12 (.edge 18 n106 (.color 4 n915 n915)) (.color 11 n915 n915))
private def n1149 : Certificate := (.color 20 (.witness 29) (.witness 98))
private def n1153 : Certificate := (.edge 14 n36 (.color 17 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93))))
private def n1156 : Certificate := (.color 18 n903 n1149)
private def n1157 : Certificate := (.color 18 n1149 n905)
private def n1159 : Certificate := (.edge 16 (.edge 17 n44 (.color 14 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.color 4 n1156 n1157))
private def n1165 : Certificate := (.edge 16 (.edge 17 n44 (.color 5 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.color 13 n1156 n1157))
private def n1176 : Certificate := (.color 8 (.witness 77) (.witness 50))
private def n1177 : Certificate := (.color 7 n386 n1176)
private def n1178 : Certificate := (.color 7 n1176 n389)
private def n1182 : Certificate := (.edge 18 (.edge 12 n106 (.color 5 (.color 19 (.witness 34) n1149) (.color 19 n1149 (.witness 93)))) (.edge 4 (.edge 5 n484 (.color 0 n1177 n1178)) n794))
private def n1185 : Certificate := (.color 7 (.witness 85) (.witness 42))
private def n1189 : Certificate := (.edge 19 n129 (.edge 4 (.edge 5 n484 (.color 0 n1185 n1185)) (.color 0 (.color 7 n440 n842) (.color 7 n842 n441))))
private def n1191 : Certificate := (.color 4 (.witness 70) (.witness 57))
private def n1192 : Certificate := (.color 0 n1191 n1191)
private def n1198 : Certificate := (.color 8 (.witness 45) (.witness 82))
private def n1203 : Certificate := (.edge 19 (.edge 12 n77 (.color 4 n1156 n1157)) (.edge 4 (.edge 5 n484 n555) (.color 0 (.color 7 n429 n1198) (.color 7 n1198 n432))))
private def n1208 : Certificate := (.edge 5 n484 (.color 8 (.color 12 n233 n605) (.color 12 n605 n232)))
private def n1213 : Certificate := (.color 7 (.witness 53) (.witness 74))
private def n1215 : Certificate := (.edge 12 (.edge 14 n77 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 0 n1213 n1213))
private def n1218 : Certificate := (.witness 88)
private def n1219 : Certificate := (.color 5 (.witness 38) (.witness 89))
private def n1221 : Certificate := (.witness 39)
private def n1223 : Certificate := (.color 0 (.color 4 (.witness 88) (.color 5 (.witness 38) (.witness 89))) (.color 4 (.color 5 (.witness 38) (.witness 89)) (.witness 39)))
private def n1232 : Certificate := (.edge 14 (.edge 17 n306 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7)))) n1192)
private def n1234 : Certificate := (.color 11 (.witness 98) (.witness 29))
private def n1239 : Certificate := (.color 12 (.witness 98) (.witness 29))
private def n1243 : Certificate := (.edge 10 (.edge 17 n305 (.edge 19 n76 (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.color 6 n1132 n1133))) (.edge 13 (.edge 11 (.edge 16 n331 n1140) (.color 12 n915 n915)) (.witness 38)))))) (.edge 6 (.edge 11 n1102 (.edge 12 n1103 (.edge 20 (.edge 4 (.edge 5 n484 (.edge 13 n1153 n1159)) (.edge 13 (.edge 14 n36 n1165) (.color 16 n1156 n1157))) n591))) (.edge 20 (.edge 13 (.edge 14 n36 (.edge 16 (.edge 11 n331 (.edge 17 n44 n1182)) (.edge 18 (.edge 12 n106 n1189) n1192))) (.edge 17 (.edge 16 n44 (.edge 14 (.edge 11 n306 n1203) (.color 4 n697 n698))) (.edge 19 (.edge 18 n129 (.edge 4 n1208 n1215)) n1223))) (.edge 11 (.edge 13 (.edge 16 n331 (.edge 12 (.edge 18 n106 n1232) n1234)) (.color 11 n1034 n1035)) n1239))))
private def n1247 : Certificate := (.triangle 17)
private def n1251 : Certificate := (.color 12 (.witness 105) (.color 14 (.witness 18) (.witness 109)))
private def n1252 : Certificate := (.color 12 (.color 14 (.witness 18) (.witness 109)) (.witness 22))
private def n1259 : Certificate := (.edge 13 (.edge 18 n106 (.color 3 n789 n789)) (.color 11 n789 n789))
private def n1267 : Certificate := (.color 19 (.witness 45) (.witness 82))
private def n1269 : Certificate := (.edge 14 n77 (.color 17 n1267 n1267))
private def n1272 : Certificate := (.color 18 n903 n1267)
private def n1273 : Certificate := (.color 18 n1267 n905)
private def n1275 : Certificate := (.edge 15 (.edge 17 n83 (.color 14 n1267 n1267)) (.color 3 n1272 n1273))
private def n1281 : Certificate := (.edge 15 (.edge 17 n83 (.color 5 n1267 n1267)) (.color 12 n1272 n1273))
private def n1290 : Certificate := (.color 9 (.witness 77) (.witness 50))
private def n1296 : Certificate := (.edge 18 (.edge 13 n106 (.color 5 n1267 n1267)) (.edge 3 (.edge 5 n295 (.color 0 (.color 7 n386 n1290) (.color 7 n1290 n389))) n794))
private def n1299 : Certificate := (.color 7 (.witness 101) (.witness 26))
private def n1302 : Certificate := (.color 9 (.witness 25) (.witness 102))
private def n1307 : Certificate := (.edge 20 n129 (.edge 3 (.edge 5 n295 (.color 0 n1299 n1299)) (.color 0 (.color 7 n577 n1302) (.color 7 n1302 n578))))
private def n1309 : Certificate := (.color 3 (.witness 70) (.witness 57))
private def n1310 : Certificate := (.color 0 n1309 n1309)
private def n1316 : Certificate := (.color 9 (.witness 29) (.witness 98))
private def n1321 : Certificate := (.edge 20 (.edge 13 n36 (.color 3 n1272 n1273)) (.edge 3 (.edge 5 n295 n414) (.color 0 (.color 7 n567 n1316) (.color 7 n1316 n570))))
private def n1326 : Certificate := (.edge 5 n295 (.color 9 n800 n801))
private def n1331 : Certificate := (.edge 13 (.edge 14 n36 (.color 7 (.color 11 n29 n657) (.color 11 n657 n24))) (.color 0 n1213 n1213))
private def n1334 : Certificate := (.witness 104)
private def n1335 : Certificate := (.color 5 (.witness 22) (.witness 105))
private def n1337 : Certificate := (.witness 23)
private def n1339 : Certificate := (.color 0 (.color 3 n1334 n1335) (.color 3 n1335 n1337))
private def n1345 : Certificate := (.edge 14 (.edge 17 n306 (.edge 20 n36 (.color 0 (.witness 120) (.witness 7)))) n1310)
private def n1347 : Certificate := (.color 11 (.witness 82) (.witness 45))
private def n1352 : Certificate := (.color 13 (.witness 82) (.witness 45))
private def n1357 : Certificate := (.edge 10 (.edge 17 n305 (.edge 20 n35 (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 13 n1247 (.color 6 n1251 n1252))) (.edge 12 (.edge 11 (.edge 15 n486 n1259) n789) (.witness 22)))))) (.edge 6 (.edge 11 n1102 (.edge 13 n1247 (.edge 19 (.edge 3 (.edge 5 n295 (.edge 12 n1269 n1275)) (.edge 12 (.edge 14 n77 n1281) (.color 15 n1272 n1273))) n459))) (.edge 19 (.edge 12 (.edge 14 n77 (.edge 15 (.edge 11 n486 (.edge 17 n83 n1296)) (.edge 18 (.edge 13 n106 n1307) n1310))) (.edge 17 (.edge 15 n83 (.edge 14 (.edge 11 n306 n1321) (.color 3 n669 n670))) (.edge 20 (.edge 18 n129 (.edge 3 n1326 n1331)) n1339))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 18 n106 n1345) n1347)) (.color 11 (.color 13 n456 n457) (.color 13 n457 n459))) (.color 12 n1352 n1352)))))
private def n1360 : Certificate := (.triangle 18)
private def n1361 : Certificate := (.color 18 (.witness 77) (.witness 50))
private def n1363 : Certificate := (.edge 13 n106 (.color 16 n1361 n1361))
private def n1367 : Certificate := (.edge 15 (.edge 16 n110 (.color 13 n1361 n1361)) (.color 3 n1361 n1361))
private def n1373 : Certificate := (.edge 15 (.edge 16 n110 (.color 4 n1361 n1361)) (.color 12 n1361 n1361))
private def n1382 : Certificate := (.color 10 (.witness 45) (.witness 82))
private def n1388 : Certificate := (.edge 19 (.edge 14 n77 (.color 4 n1361 n1361)) (.edge 3 (.edge 4 n9 (.color 0 (.color 7 n429 n1382) (.color 7 n1382 n432))) n555))
private def n1393 : Certificate := (.edge 20 n129 (.edge 3 (.edge 4 n9 (.color 0 n1299 n1299)) (.color 0 (.color 7 n577 n999) (.color 7 n999 n578))))
private def n1395 : Certificate := (.color 3 (.witness 38) (.witness 89))
private def n1402 : Certificate := (.color 10 (.witness 29) (.witness 98))
private def n1407 : Certificate := (.edge 20 (.edge 14 n36 (.color 3 n1361 n1361)) (.edge 3 (.edge 4 n9 n414) (.color 0 (.color 7 n567 n1402) (.color 7 n1402 n570))))
private def n1412 : Certificate := (.edge 4 n9 (.color 13 (.color 18 n233 n468) (.color 18 n468 n232)))
private def n1416 : Certificate := (.color 7 (.color 11 (.witness 81) n548) (.color 11 n548 (.witness 46)))
private def n1417 : Certificate := (.edge 13 (.edge 14 n36 (.color 0 n1185 n1185)) n1416)
private def n1420 : Certificate := (.color 4 (.witness 22) (.witness 105))
private def n1430 : Certificate := (.edge 14 (.edge 19 n77 (.edge 20 n36 (.color 0 (.witness 120) (.witness 7)))) (.color 0 (.color 7 n243 n242) (.color 7 n243 n242)))
private def n1437 : Certificate := (.color 14 (.witness 50) (.witness 77))
private def n1438 : Certificate := (.color 13 n233 n1437)
private def n1439 : Certificate := (.color 13 n1437 n232)
private def n1444 : Certificate := (.edge 5 n10 (.edge 6 (.edge 11 n1102 (.edge 14 n1360 (.edge 18 (.edge 3 (.edge 4 n9 (.edge 12 n1363 n1367)) (.edge 12 (.edge 13 n106 n1373) (.color 15 n1361 n1361))) (.witness 50)))) (.edge 18 (.edge 12 (.edge 13 n106 (.edge 15 (.edge 11 n486 (.edge 16 n110 n1388)) (.edge 19 (.edge 14 n77 n1393) (.color 0 n1395 n1395)))) (.edge 16 (.edge 15 n110 (.edge 13 (.edge 11 n331 n1407) (.color 3 n421 n421))) (.edge 20 (.edge 19 n129 (.edge 3 n1412 n1417)) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 16 n331 n1430) (.color 11 n558 n558))) (.color 11 n417 n417)) (.color 12 n1438 n1439)))))
private def n1446 : Certificate := (.color 11 (.witness 114) (.witness 13))
private def n1448 : Certificate := (.edge 20 n36 (.color 7 n1446 n1446))
private def n1453 : Certificate := (.edge 3 (.edge 19 n295 (.edge 4 (.edge 20 n484 n1446) n1310)) n1192)
private def n1454 : Certificate := (.witness 56)
private def n1455 : Certificate := (.witness 71)
private def n1456 : Certificate := (.color 0 (.witness 56) (.witness 71))
private def n1463 : Certificate := (.edge 3 (.edge 18 n9 (.edge 5 (.edge 20 n484 n1446) (.color 0 n1395 n1395))) n1223)
private def n1464 : Certificate := (.color 0 (.witness 88) (.witness 39))
private def n1469 : Certificate := (.color 11 (.witness 50) (.witness 77))
private def n1472 : Certificate := (.edge 18 (.edge 3 n9 (.color 17 (.color 19 (.witness 38) n599) (.color 19 n599 (.witness 89)))) (.edge 16 (.edge 17 n44 n1469) n1456))
private def n1476 : Certificate := (.edge 18 n129 (.edge 3 (.edge 5 n295 (.edge 16 (.edge 17 n44 n1469) n1456)) n687))
private def n1478 : Certificate := (.edge 16 (.edge 17 n44 n1464) n1347)
private def n1481 : Certificate := (.edge 18 n9 n357)
private def n1482 : Certificate := (.color 0 n357 n357)
private def n1494 : Certificate := (.edge 4 n9 (.edge 19 (.edge 5 n295 (.color 3 n421 n421)) n1464))
private def n1496 : Certificate := (.edge 20 (.edge 19 n129 n1223) n1234)
private def n1499 : Certificate := (.edge 19 n295 n619)
private def n1500 : Certificate := (.color 4 (.witness 72) n619)
private def n1501 : Certificate := (.color 4 n619 (.witness 55))
private def n1502 : Certificate := (.color 0 n1500 n1501)
private def n1509 : Certificate := (.edge 5 n484 (.color 4 n421 n421))
private def n1514 : Certificate := (.edge 19 (.edge 18 n129 (.color 0 (.color 3 (.witness 72) n619) (.color 3 n619 (.witness 55)))) n1347)
private def n1519 : Certificate := (.edge 18 n9 (.edge 5 (.edge 19 n295 n1446) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))
private def n1521 : Certificate := (.color 0 (.witness 104) (.witness 23))
private def n1525 : Certificate := (.edge 4 n9 (.color 17 n464 n464))
private def n1527 : Certificate := (.edge 15 (.edge 17 n83 n1469) n1456)
private def n1531 : Certificate := (.edge 4 (.edge 5 n484 n1527) n657)
private def n1533 : Certificate := (.edge 17 n83 n1521)
private def n1545 : Certificate := (.edge 6 n1102 (.edge 12 (.edge 15 (.triangle 25) (.edge 13 (.edge 18 n106 (.edge 16 (.triangle 26) (.edge 14 (.edge 19 n77 n1448) (.edge 5 n1453 n1456)))) (.edge 14 (.edge 19 n77 (.edge 17 n306 (.edge 4 n1463 n1464))) (.edge 20 (.edge 4 (.edge 5 n484 n1472) (.edge 19 n1476 n1478)) (.edge 3 (.edge 4 n1481 n1482) (.witness 25)))))) (.edge 16 (.edge 13 (.triangle 26) (.edge 17 (.edge 20 (.triangle 33) (.edge 14 n306 (.edge 15 n356 n357))) (.edge 18 (.edge 15 (.triangle 31) (.edge 3 n1494 n1496)) (.edge 5 (.edge 3 n1499 n1502) (.witness 54))))) (.edge 14 (.edge 17 n306 (.edge 20 (.edge 13 (.triangle 30) (.edge 4 n1509 n1514)) (.edge 3 (.edge 4 n1519 n1339) n1521))) (.edge 19 (.edge 3 (.edge 5 n295 (.edge 18 n1525 n1527)) (.edge 20 (.edge 18 n129 n1531) (.edge 15 n1533 n1234))) (.edge 4 (.edge 3 (.edge 18 n9 n507) (.color 0 n507 n507)) (.witness 41)))))))
private def n1555 : Certificate := (.edge 14 n77 (.edge 15 (.edge 16 n110 (.color 7 (.color 15 n165 (.color 17 (.witness 18) (.witness 109))) (.color 15 (.color 17 (.witness 18) (.witness 109)) n164))) (.color 0 (.color 6 (.witness 24) n1299) (.color 6 n1299 (.witness 103)))))
private def n1557 : Certificate := (.color 6 (.witness 105) (.witness 22))
private def n1558 : Certificate := (.color 0 n1557 n1557)
private def n1560 : Certificate := (.edge 16 n110 (.edge 17 n83 n1558))
private def n1565 : Certificate := (.color 6 (.witness 25) (.witness 102))
private def n1566 : Certificate := (.color 0 n1565 n1565)
private def n1570 : Certificate := (.color 15 (.witness 98) (.witness 29))
private def n1583 : Certificate := (.edge 14 n36 (.edge 16 (.edge 15 n110 (.color 7 (.color 16 (.witness 85) (.color 17 (.witness 34) (.witness 93))) (.color 16 (.color 17 (.witness 34) (.witness 93)) (.witness 42)))) (.color 0 (.color 6 n182 n1185) (.color 6 n1185 n185))))
private def n1585 : Certificate := (.color 6 (.witness 89) (.witness 38))
private def n1588 : Certificate := (.edge 15 n110 (.edge 17 n44 (.color 0 n1585 n1585)))
private def n1598 : Certificate := (.color 3 (.witness 98) (.witness 29))
private def n1599 : Certificate := (.color 0 n1598 n1598)
private def n1602 : Certificate := (.color 6 n1352 n1352)
private def n1605 : Certificate := (.color 16 (.witness 82) (.witness 45))
private def n1616 : Certificate := (.edge 13 n36 (.edge 17 (.edge 15 n83 (.color 7 (.color 16 n903 n905) (.color 16 n903 n905))) (.color 0 (.color 6 (.witness 72) n1213) (.color 6 n1213 (.witness 55)))))
private def n1618 : Certificate := (.color 6 (.witness 57) (.witness 70))
private def n1619 : Certificate := (.color 0 n1618 n1618)
private def n1621 : Certificate := (.edge 15 n83 (.edge 16 n44 n1619))
private def n1636 : Certificate := (.color 17 (.witness 50) (.witness 77))
private def n1639 : Certificate := (.color 20 (.witness 13) (.witness 114))
private def n1650 : Certificate := (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 (.edge 4 n9 (.edge 5 n295 (.edge 12 (.edge 13 n106 n1555) (.edge 15 n1560 n154)))) (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 15 n163 n1566))) n1570))) (.edge 4 (.edge 3 n9 (.edge 20 (.edge 5 n484 (.edge 13 (.edge 12 n106 n1583) (.edge 16 n1588 n199))) (.color 12 (.color 15 (.witness 98) (.color 18 n365 n364)) (.color 15 (.color 18 n365 n364) (.witness 29))))) (.edge 13 (.edge 12 n106 (.edge 16 (.edge 15 n110 (.edge 20 n215 n1599)) n1602)) n1605))) (.edge 19 (.edge 5 (.edge 3 n295 (.edge 20 (.edge 4 n484 (.edge 14 (.edge 12 n77 n1616) (.edge 17 n1621 n250))) (.color 12 (.color 15 (.witness 98) (.color 19 n365 n364)) (.color 15 (.color 19 n365 n364) (.witness 29))))) (.edge 14 (.edge 12 n77 (.edge 17 (.edge 15 n83 (.edge 20 n264 n1599)) (.color 6 (.color 13 n233 n1437) (.color 13 n1437 n232)))) n1636)) (.edge 20 (.edge 4 (.edge 5 n484 (.color 14 (.color 17 (.witness 50) n1639) (.color 17 n1639 (.witness 77)))) (.color 13 (.color 16 n456 n1639) (.color 16 n1639 n459))) n365)))
private def n1659 : Certificate := (.color 11 n364 (.color 17 (.witness 5) (.witness 122)))
private def n1660 : Certificate := (.color 11 (.color 17 (.witness 5) (.witness 122)) n365)
private def n1665 : Certificate := (.edge 16 n331 n1446)
private def n1666 : Certificate := (.color 6 n1446 n1446)
private def n1674 : Certificate := (.color 14 (.witness 58) (.witness 69))
private def n1675 : Certificate := (.edge 17 n306 n1674)
private def n1677 : Certificate := (.color 13 (.witness 65) n1674)
private def n1678 : Certificate := (.color 13 n1674 n13)
private def n1680 : Certificate := (.edge 12 (.edge 19 n77 n1674) (.color 6 n1677 n1678))
private def n1686 : Certificate := (.edge 12 (.edge 19 n77 (.color 10 n1674 n1674)) (.color 11 n1677 n1678))
private def n1695 : Certificate := (.color 4 (.witness 90) (.witness 37))
private def n1701 : Certificate := (.edge 13 (.edge 16 n331 (.color 10 n1674 n1674)) (.edge 6 (.edge 10 n1360 (.color 0 (.color 3 (.witness 36) n1695) (.color 3 n1695 (.witness 91)))) (.color 0 n1395 n1395)))
private def n1704 : Certificate := (.color 3 (.witness 106) (.witness 21))
private def n1708 : Certificate := (.edge 20 n36 (.edge 6 (.edge 10 n1360 (.color 0 n1704 n1704)) (.color 0 (.color 3 n1334 n1420) (.color 3 n1420 n1337))))
private def n1710 : Certificate := (.color 6 (.witness 73) (.witness 54))
private def n1711 : Certificate := (.color 0 n1710 n1710)
private def n1724 : Certificate := (.edge 20 (.edge 13 n36 (.edge 16 n44 (.color 0 (.color 6 (.witness 65) n13) (.color 6 (.witness 65) n13)))) (.edge 6 (.edge 10 n1360 n1599) (.color 0 (.color 3 n567 n568) (.color 3 n568 n570))))
private def n1729 : Certificate := (.edge 10 n1360 (.color 4 (.color 16 n456 n1639) (.color 16 n1639 n459)))
private def n1732 : Certificate := (.edge 16 (.edge 17 n44 n558) (.color 0 n430 n430))
private def n1735 : Certificate := (.witness 112)
private def n1736 : Certificate := (.color 10 n365 n364)
private def n1738 : Certificate := (.witness 15)
private def n1740 : Certificate := (.color 0 (.color 6 n1735 n1736) (.color 6 n1736 n1738))
private def n1744 : Certificate := (.edge 17 (.edge 19 n83 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) n1711)
private def n1746 : Certificate := (.color 15 (.witness 69) (.witness 58))
private def n1750 : Certificate := (.color 16 (.witness 69) (.witness 58))
private def n1759 : Certificate := (.edge 5 (.edge 19 n295 (.edge 20 n484 (.edge 10 n10 (.edge 2 (.edge 15 n5 (.edge 16 n8 (.color 2 n1659 n1660))) (.edge 11 (.edge 12 (.edge 15 n486 n1446) (.edge 13 n1665 n1666)) n365))))) (.edge 2 (.edge 15 n5 (.edge 16 n8 (.edge 14 (.edge 6 (.edge 10 n1360 (.edge 11 n1675 n1680)) (.edge 11 (.edge 17 n306 n1686) (.color 12 n1677 n1678))) (.witness 58)))) (.edge 14 (.edge 11 (.edge 17 n306 (.edge 12 (.edge 15 n486 (.edge 19 n77 n1701)) (.edge 13 (.edge 16 n331 n1708) n1711))) (.edge 19 (.edge 12 n77 (.edge 17 (.edge 15 n83 n1724) (.color 6 n1438 n1439))) (.edge 20 (.edge 13 n36 (.edge 6 n1729 n1732)) (.color 0 (.color 6 n1735 n1736) (.color 6 n1736 n1738))))) (.edge 11 (.edge 15 (.edge 12 n486 (.edge 16 (.edge 13 n331 n1744) (.color 11 n1746 n1746))) (.color 11 n1750 n1750)) (.color 15 (.color 16 (.witness 69) n1636) (.color 16 n1636 (.witness 58)))))))
private def n1762 : Certificate := (.color 13 (.witness 90) (.witness 37))
private def n1763 : Certificate := (.edge 16 n331 n1762)
private def n1766 : Certificate := (.edge 12 (.edge 18 n106 n1762) (.color 6 n1762 n1762))
private def n1772 : Certificate := (.edge 12 (.edge 18 n106 (.color 9 n1762 n1762)) (.color 11 n1762 n1762))
private def n1781 : Certificate := (.color 5 (.witness 58) (.witness 69))
private def n1787 : Certificate := (.edge 14 (.edge 17 n306 (.color 9 n1762 n1762)) (.edge 6 (.edge 9 n1247 (.color 0 (.color 3 (.witness 68) n1781) (.color 3 n1781 (.witness 59)))) n1310))
private def n1792 : Certificate := (.edge 20 n36 (.edge 6 (.edge 9 n1247 (.color 0 n1704 n1704)) n1339))
private def n1794 : Certificate := (.color 6 (.witness 41) (.witness 86))
private def n1808 : Certificate := (.edge 20 (.edge 14 n36 (.edge 17 n44 (.color 0 (.color 6 (.witness 33) (.witness 94)) (.color 6 (.witness 33) (.witness 94))))) (.edge 6 (.edge 9 n1247 n1599) (.color 0 (.color 3 n567 n676) (.color 3 n676 n570))))
private def n1812 : Certificate := (.edge 9 n1247 (.color 13 (.color 16 n456 n1639) (.color 16 n1639 n459)))
private def n1815 : Certificate := (.edge 16 (.edge 17 n44 (.color 0 n387 n387)) n821)
private def n1818 : Certificate := (.color 9 (.witness 13) (.witness 114))
private def n1826 : Certificate := (.color 3 (.witness 74) (.witness 53))
private def n1828 : Certificate := (.edge 17 (.edge 14 n306 (.edge 20 n44 (.color 0 (.witness 116) (.witness 11)))) (.color 0 n1826 n1826))
private def n1830 : Certificate := (.color 6 n1347 n1347)
private def n1833 : Certificate := (.color 17 (.witness 37) (.witness 90))
private def n1842 : Certificate := (.edge 10 n10 (.edge 2 (.edge 15 n5 (.edge 17 n12 (.edge 13 (.edge 6 (.edge 9 n1247 (.edge 11 n1763 n1766)) (.edge 11 (.edge 16 n331 n1772) (.color 12 n1762 n1762))) (.witness 37)))) (.edge 13 (.edge 11 (.edge 16 n331 (.edge 12 (.edge 15 n486 (.edge 18 n106 n1787)) (.edge 14 (.edge 17 n306 n1792) (.color 0 n1794 n1794)))) (.edge 18 (.edge 12 n106 (.edge 16 (.edge 15 n110 n1808) n1602)) (.edge 20 (.edge 14 n36 (.edge 6 n1812 n1815)) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738))))) (.edge 11 (.edge 15 (.edge 12 n486 (.edge 16 (.edge 18 n110 n1828) n1830)) (.color 11 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.color 15 n1605 n1605)))))
private def n1844 : Certificate := (.color 15 (.witness 101) (.witness 26))
private def n1846 : Certificate := (.edge 20 n44 (.color 3 n1844 n1844))
private def n1852 : Certificate := (.edge 6 (.edge 14 n1360 (.edge 9 (.edge 20 n35 (.color 11 n1844 n1844)) n1711)) (.color 0 n749 n749))
private def n1859 : Certificate := (.edge 6 (.edge 13 n1247 (.edge 10 (.edge 20 n35 (.color 11 n1844 n1844)) (.color 0 n1794 n1794))) n849)
private def n1866 : Certificate := (.edge 13 (.edge 6 n1247 (.color 14 (.color 19 n178 n468) (.color 19 n468 n175))) (.edge 18 (.edge 19 n129 n1830) n399))
private def n1870 : Certificate := (.edge 13 n36 (.edge 6 (.edge 10 n1360 (.edge 18 (.edge 19 n129 n1830) n399)) n421))
private def n1872 : Certificate := (.color 6 n1469 n1469)
private def n1873 : Certificate := (.edge 18 (.edge 19 n129 n442) n1872)
private def n1876 : Certificate := (.edge 13 n1247 n1557)
private def n1883 : Certificate := (.edge 13 n106 (.color 6 n1251 n1252))
private def n1889 : Certificate := (.edge 9 n1247 (.edge 14 (.edge 10 n1360 n1602) n442))
private def n1891 : Certificate := (.edge 20 (.edge 14 n36 n849) n171)
private def n1894 : Certificate := (.edge 14 n1360 n1382)
private def n1897 : Certificate := (.color 0 (.color 9 n429 n1382) (.color 9 n1382 n432))
private def n1904 : Certificate := (.edge 10 n35 (.color 9 n1352 n1352))
private def n1909 : Certificate := (.edge 14 (.edge 13 n36 (.color 0 (.color 6 n429 n1382) (.color 6 n1382 n432))) n1746)
private def n1914 : Certificate := (.edge 13 n1247 (.edge 10 (.edge 14 n1360 n1844) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738))))
private def n1916 : Certificate := (.color 0 (.witness 112) (.witness 15))
private def n1920 : Certificate := (.edge 9 n1247 n1437)
private def n1921 : Certificate := (.color 15 (.witness 37) (.witness 90))
private def n1923 : Certificate := (.edge 12 (.edge 19 n77 n1921) n399)
private def n1927 : Certificate := (.edge 9 (.edge 10 n35 n1923) n558)
private def n1929 : Certificate := (.edge 19 n77 n1916)
private def n1941 : Certificate := (.edge 2 n5 (.edge 11 (.edge 12 n486 (.edge 16 (.edge 13 n331 (.edge 18 n110 (.edge 17 (.edge 14 n306 n1846) (.edge 10 n1852 n399)))) (.edge 17 (.edge 14 n306 (.edge 19 n83 (.edge 9 n1859 n442))) (.edge 20 (.edge 9 (.edge 10 n35 n1866) (.edge 14 n1870 n1873)) (.edge 6 (.edge 9 n1876 n1558) (.witness 22)))))) (.edge 18 (.edge 16 n110 (.edge 19 (.edge 20 n129 (.edge 17 n83 (.edge 12 n1883 n1557))) (.edge 13 (.edge 12 n106 (.edge 6 n1889 n1891)) (.edge 10 (.edge 6 n1894 n1897) n459)))) (.edge 17 (.edge 19 n83 (.edge 20 (.edge 16 n44 (.edge 9 n1904 n1909)) (.edge 6 (.edge 9 n1914 n1740) n1916))) (.edge 14 (.edge 6 (.edge 10 n1360 (.edge 13 n1920 n1923)) (.edge 20 (.edge 13 n36 n1927) (.edge 12 n1929 n171))) (.edge 9 (.edge 6 (.edge 13 n1247 n1290) (.color 0 n1290 n1290)) (.witness 50)))))))
private def n1951 : Certificate := (.edge 17 n306 (.edge 12 (.edge 18 n106 (.color 3 (.color 12 (.witness 106) (.color 19 (.witness 5) (.witness 122))) (.color 12 (.color 19 (.witness 5) (.witness 122)) (.witness 21)))) (.color 0 (.color 2 (.witness 20) n1704) (.color 2 n1704 (.witness 107)))))
private def n1953 : Certificate := (.color 2 (.witness 114) (.witness 13))
private def n1954 : Certificate := (.color 0 n1953 n1953)
private def n1956 : Certificate := (.edge 18 n106 (.edge 19 n77 n1954))
private def n1961 : Certificate := (.edge 18 n106 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7))))
private def n1962 : Certificate := (.color 2 (.witness 22) (.witness 105))
private def n1963 : Certificate := (.color 0 n1962 n1962)
private def n1975 : Certificate := (.edge 17 n44 (.edge 18 (.edge 12 n106 (.color 3 n28 n30)) (.color 0 (.color 2 n386 n387) (.color 2 n387 n389))))
private def n1977 : Certificate := (.color 0 n183 n183)
private def n1979 : Certificate := (.edge 12 n106 (.edge 19 n129 n1977))
private def n1983 : Certificate := (.color 13 (.witness 26) (.witness 101))
private def n1989 : Certificate := (.color 6 (.witness 97) (.witness 30))
private def n1990 : Certificate := (.color 0 n1989 n1989)
private def n1996 : Certificate := (.color 18 (.witness 69) (.witness 58))
private def n2006 : Certificate := (.edge 16 n44 (.edge 19 (.edge 12 n77 (.color 3 n426 n426)) (.color 0 (.color 2 n429 n430) (.color 2 n430 n432))))
private def n2009 : Certificate := (.edge 18 n129 (.color 0 n234 n234))
private def n2010 : Certificate := (.edge 12 n77 n2009)
private def n2014 : Certificate := (.color 14 (.witness 26) (.witness 101))
private def n2015 : Certificate := (.color 12 n38 n2014)
private def n2016 : Certificate := (.color 12 n2014 n37)
private def n2025 : Certificate := (.color 19 (.witness 37) (.witness 90))
private def n2029 : Certificate := (.color 20 (.witness 26) (.witness 101))
private def n2034 : Certificate := (.color 18 n243 n2029)
private def n2035 : Certificate := (.color 18 n2029 n242)
private def n2036 : Certificate := (.color 16 n2034 n2035)
private def n2040 : Certificate := (.edge 13 (.edge 14 (.edge 20 n36 (.edge 6 (.edge 9 n1247 (.edge 10 n1360 (.edge 11 (.edge 16 n331 n1951) (.edge 12 n1956 n154)))) (.edge 11 (.edge 16 n331 (.edge 17 n306 (.edge 12 n1961 n1963))) n1091))) (.edge 9 (.edge 6 n1247 (.edge 20 (.edge 10 n35 (.edge 16 (.edge 11 n331 n1975) (.edge 18 n1979 n1456))) (.color 11 (.color 12 n38 n1983) (.color 12 n1983 n37)))) (.edge 16 (.edge 11 n331 (.edge 18 (.edge 12 n106 (.edge 20 n691 n1990)) (.color 2 n1750 n1750))) (.color 13 n1996 n1996)))) (.edge 14 (.edge 10 (.edge 6 n1360 (.edge 20 (.edge 9 n35 (.edge 17 (.edge 11 n306 n2006) (.edge 19 n2010 n1464))) (.color 11 n2015 n2016))) (.edge 17 (.edge 11 n306 (.edge 19 (.edge 12 n77 (.edge 20 n589 n1990)) (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459)))) (.color 14 n2025 n2025))) (.edge 20 (.edge 9 (.edge 10 n35 (.color 17 (.color 19 (.witness 37) n2029) (.color 19 n2029 (.witness 90)))) n2036) n164)))
private def n2048 : Certificate := (.color 15 n165 (.color 19 (.witness 10) (.witness 117)))
private def n2049 : Certificate := (.color 15 (.color 19 (.witness 10) (.witness 117)) n164)
private def n2055 : Certificate := (.edge 18 n110 (.color 12 n1844 n1844))
private def n2056 : Certificate := (.color 2 n1844 n1844)
private def n2065 : Certificate := (.edge 13 (.edge 16 n331 (.color 2 n725 n725)) n725)
private def n2071 : Certificate := (.color 9 (.witness 69) (.witness 58))
private def n2074 : Certificate := (.edge 18 n106 (.edge 14 (.edge 17 n306 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7)))) (.color 0 n2071 n2071)))
private def n2079 : Certificate := (.color 10 (.witness 53) (.witness 74))
private def n2080 : Certificate := (.color 9 (.witness 72) n2079)
private def n2081 : Certificate := (.color 9 n2079 (.witness 55))
private def n2084 : Certificate := (.edge 18 n110 (.edge 17 (.edge 14 n306 n1844) (.color 0 n2080 n2081)))
private def n2087 : Certificate := (.color 9 (.witness 85) (.witness 42))
private def n2090 : Certificate := (.edge 15 (.edge 19 n83 (.color 0 n2087 n2087)) n1081)
private def n2097 : Certificate := (.edge 16 n110 (.edge 19 (.edge 14 n77 n2056) n858))
private def n2105 : Certificate := (.edge 5 n10 (.edge 6 (.edge 13 (.triangle 17) (.edge 14 (.triangle 18) (.edge 8 (.edge 12 (.triangle 16) (.edge 18 n105 (.color 8 n2048 n2049))) (.edge 15 (.edge 11 (.edge 12 n486 n1844) (.edge 16 n2055 n2056)) (.witness 26))))) (.edge 8 (.edge 18 n105 (.edge 19 (.triangle 23) (.edge 11 (.edge 12 (.edge 15 n486 n2065) n725) (.witness 14)))) (.edge 11 (.edge 12 (.edge 15 n486 (.edge 13 (.edge 16 n331 n2074) (.color 11 n2015 n2016))) (.edge 16 (.edge 13 n331 (.edge 15 n2084 n1081)) (.edge 17 (.edge 14 n306 n2090) n1521))) (.edge 12 (.edge 18 (.edge 13 n106 (.edge 15 n2097 n1091)) (.color 12 (.color 15 n38 n254) (.color 15 n254 n37))) n171)))))
private def n2108 : Certificate := (.edge 17 n44 (.edge 14 n36 n107))
private def n2111 : Certificate := (.color 0 (.color 2 n567 n676) (.color 2 n676 n570))
private def n2120 : Certificate := (.color 2 n171 n171)
private def n2122 : Certificate := (.edge 5 n12 (.edge 11 (.edge 14 n306 (.edge 15 (.edge 19 n83 (.color 0 n182 n185)) n1081)) n2120))
private def n2127 : Certificate := (.edge 11 (.edge 14 n306 (.color 15 n669 n670)) (.edge 15 (.edge 19 n83 n1352) (.color 0 n567 n570)))
private def n2134 : Certificate := (.edge 15 n486 (.edge 19 n77 (.color 0 (.witness 120) (.witness 7))))
private def n2135 : Certificate := (.color 9 (.witness 21) (.witness 106))
private def n2138 : Certificate := (.color 0 (.color 8 n1334 n2135) (.color 8 n2135 n1337))
private def n2147 : Certificate := (.edge 19 n83 (.edge 2 (.edge 5 n12 (.color 0 (.color 8 n182 n2087) (.color 8 n2087 n185))) (.color 0 n842 n842)))
private def n2150 : Certificate := (.color 2 (.witness 70) (.witness 57))
private def n2160 : Certificate := (.edge 15 n83 (.edge 2 (.edge 5 n12 n217) (.color 0 (.color 8 n567 n1316) (.color 8 n1316 n570))))
private def n2161 : Certificate := (.color 13 (.witness 74) (.witness 53))
private def n2164 : Certificate := (.color 5 (.witness 14) (.witness 113))
private def n2176 : Certificate := (.edge 6 n1247 (.edge 18 (.edge 12 n106 (.edge 8 n105 (.edge 16 (.edge 11 n331 (.edge 15 n110 (.edge 20 n2108 n2111))) (.edge 20 (.edge 14 n36 (.edge 19 n129 n1977)) (.edge 17 (.edge 2 n2122 n2127) n1521))))) (.edge 11 (.edge 16 n331 (.edge 14 (.edge 17 n306 (.edge 20 n36 (.edge 12 n2134 n2138))) (.edge 15 (.edge 12 n486 (.edge 17 n2147 n781)) (.color 0 n2150 n2150)))) (.edge 14 (.edge 20 n36 (.edge 19 (.edge 12 n77 (.edge 17 n2160 n2161)) (.color 0 (.color 2 n1735 n2164) (.color 2 n2164 n1738)))) (.edge 17 (.edge 2 (.edge 5 n12 n275) (.color 15 (.color 16 n637 n275) (.color 16 n275 n639))) (.witness 49))))))
private def n2178 : Certificate := (.edge 11 n486 (.edge 14 n77 n161))
private def n2181 : Certificate := (.color 0 (.color 6 n1334 n2135) (.color 6 n2135 n1337))
private def n2190 : Certificate := (.edge 14 n306 (.edge 2 (.edge 5 n12 (.color 0 (.color 6 n182 n2087) (.color 6 n2087 n185))) (.color 0 n1794 n1794)))
private def n2193 : Certificate := (.color 2 (.color 11 n456 n1921) (.color 11 n1921 n459))
private def n2196 : Certificate := (.color 2 (.witness 82) (.witness 45))
private def n2206 : Certificate := (.edge 11 n306 (.edge 2 (.edge 5 n12 n1990) (.color 0 (.color 6 n567 n1316) (.color 6 n1316 n570))))
private def n2207 : Certificate := (.color 18 (.witness 74) (.witness 53))
private def n2210 : Certificate := (.color 5 (.witness 26) (.witness 101))
private def n2223 : Certificate := (.color 17 (.witness 53) (.witness 74))
private def n2227 : Certificate := (.color 8 (.witness 101) (.witness 26))
private def n2228 : Certificate := (.edge 20 n44 n2227)
private def n2237 : Certificate := (.edge 6 (.edge 8 (.edge 12 n1103 (.color 2 (.color 11 n903 n2223) (.color 11 n2223 n905))) (.color 0 (.color 6 n1454 n2071) (.color 6 n2071 n1455))) n1456)
private def n2248 : Certificate := (.edge 6 (.edge 8 (.edge 12 n1103 (.color 11 (.color 16 n903 n2223) (.color 16 n2223 n905))) n579) (.color 0 (.color 8 n577 n1302) (.color 8 n1302 n578)))
private def n2260 : Certificate := (.edge 5 n12 (.edge 6 (.edge 8 n1103 (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242))) (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))))
private def n2264 : Certificate := (.edge 6 (.edge 8 n1103 (.edge 16 (.edge 20 n44 n579) n1619)) n687)
private def n2270 : Certificate := (.color 6 (.witness 113) (.witness 14))
private def n2276 : Certificate := (.edge 8 (.edge 12 n1103 (.color 2 (.color 15 n903 n2223) (.color 15 n2223 n905))) n199)
private def n2279 : Certificate := (.color 0 (.color 8 (.witness 44) n857) (.color 8 n857 (.witness 83)))
private def n2285 : Certificate := (.edge 8 (.edge 12 n1103 (.color 15 (.color 16 n903 n2223) (.color 16 n2223 n905))) (.color 0 (.color 6 n1735 n1818) (.color 6 n1818 n1738)))
private def n2292 : Certificate := (.color 12 (.witness 74) (.witness 53))
private def n2298 : Certificate := (.edge 18 (.edge 8 n105 (.edge 15 (.edge 16 n110 (.edge 19 (.edge 17 n83 (.edge 20 n129 (.edge 12 n2178 n2181))) (.edge 11 (.edge 12 n486 (.edge 17 n2190 n2193)) (.color 0 n2196 n2196)))) (.edge 19 (.edge 20 n129 (.edge 14 (.edge 12 n77 (.edge 17 n2206 n2207)) (.color 0 (.color 2 n577 n2210) (.color 2 n2210 n578)))) (.edge 17 (.edge 2 (.edge 5 n12 (.color 14 n1833 n1833)) (.color 11 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.witness 37))))) (.edge 17 (.edge 11 (.edge 14 n306 (.edge 15 (.edge 12 n486 (.edge 19 n83 (.color 5 n2223 n2223))) (.edge 2 (.edge 5 n12 (.edge 16 n2228 n2237)) (.edge 16 (.edge 20 n44 n2248) n1618)))) (.edge 19 (.edge 15 n83 (.edge 12 (.edge 14 n77 (.edge 2 n2260 n2264)) (.color 2 (.color 16 n903 n2223) (.color 16 n2223 n905)))) (.edge 2 (.edge 5 n12 (.edge 16 (.edge 20 n44 n2270) (.edge 6 n2276 n2279))) (.edge 16 (.edge 20 n44 (.edge 6 n2285 n1916)) n1198)))) (.edge 12 (.edge 6 (.edge 8 n1103 n2292) (.color 11 n2292 n2292)) (.witness 53))))
private def n2305 : Certificate := (.edge 12 n77 (.edge 15 n83 (.color 8 (.color 18 n903 n905) (.color 18 n903 n905))))
private def n2308 : Certificate := (.color 0 (.color 6 n429 n1198) (.color 6 n1198 n432))
private def n2319 : Certificate := (.color 6 (.color 12 n178 n1352) (.color 12 n1352 n175))
private def n2321 : Certificate := (.edge 8 n1103 (.edge 11 (.edge 15 n486 (.edge 13 (.edge 18 n106 (.color 0 (.witness 68) (.witness 59))) n1830)) n2319))
private def n2329 : Certificate := (.edge 11 (.edge 15 n486 (.color 8 (.color 12 n178 n702) (.color 12 n702 n175))) (.edge 13 (.edge 18 n106 n657) (.color 0 n429 n432)))
private def n2337 : Certificate := (.edge 13 n331 (.edge 18 n110 (.color 0 (.witness 116) (.witness 11))))
private def n2338 : Certificate := (.color 5 (.witness 42) (.witness 85))
private def n2341 : Certificate := (.color 0 (.color 4 n440 n2338) (.color 4 n2338 n441))
private def n2345 : Certificate := (.color 4 (.witness 68) n1781)
private def n2346 : Certificate := (.color 4 n1781 (.witness 59))
private def n2350 : Certificate := (.edge 18 n106 (.edge 6 (.edge 8 n1103 (.color 0 n2345 n2346)) n1192))
private def n2351 : Certificate := (.color 6 n1234 n1234)
private def n2357 : Certificate := (.color 4 (.witness 82) (.witness 45))
private def n2360 : Certificate := (.color 4 n429 n646)
private def n2361 : Certificate := (.color 4 n646 n432)
private def n2364 : Certificate := (.edge 13 n106 (.edge 6 (.edge 8 n1103 (.color 0 n2357 n2357)) (.color 0 n2360 n2361)))
private def n2367 : Certificate := (.color 8 n365 n364)
private def n2379 : Certificate := (.edge 2 n12 (.edge 20 (.edge 16 n44 (.edge 4 n484 (.edge 14 (.edge 11 n306 (.edge 13 n36 (.edge 19 n2305 n2308))) (.edge 19 (.edge 15 n83 (.edge 18 n129 n1619)) (.edge 12 (.edge 6 n2321 n2329) n442))))) (.edge 11 (.edge 14 n306 (.edge 15 (.edge 12 n486 (.edge 19 n83 (.edge 16 n2337 n2341))) (.edge 13 (.edge 16 n331 (.edge 12 n2350 n2351)) n1566))) (.edge 15 (.edge 19 n83 (.edge 18 (.edge 16 n110 (.edge 12 n2364 n1570)) (.color 0 (.color 6 n1735 n2367) (.color 6 n2367 n1738)))) (.edge 12 (.edge 6 (.edge 8 n1103 n1239) n1239) n591)))))
private def n2381 : Certificate := (.edge 11 n331 (.edge 15 n110 (.color 0 n211 n212)))
private def n2384 : Certificate := (.color 0 (.color 2 n440 n2338) (.color 2 n2338 n441))
private def n2393 : Certificate := (.edge 15 n486 (.edge 6 (.edge 8 n1103 (.color 0 (.color 2 (.witness 68) n1781) (.color 2 n1781 (.witness 59)))) (.color 0 n2150 n2150)))
private def n2396 : Certificate := (.color 6 (.color 11 n29 n2161) (.color 11 n2161 n24))
private def n2409 : Certificate := (.edge 11 n486 (.edge 6 (.edge 8 n1103 (.color 0 n2196 n2196)) (.color 0 (.color 2 n429 n646) (.color 2 n646 n432))))
private def n2412 : Certificate := (.color 8 (.color 15 (.witness 37) n2207) (.color 15 n2207 (.witness 90)))
private def n2415 : Certificate := (.color 8 (.witness 37) (.witness 90))
private def n2424 : Certificate := (.color 12 (.witness 106) (.witness 21))
private def n2428 : Certificate := (.edge 19 n77 n1695)
private def n2434 : Certificate := (.edge 2 (.edge 4 (.edge 16 n8 (.color 6 (.color 11 (.witness 17) n2424) (.color 11 n2424 (.witness 110)))) (.color 0 (.color 2 n577 n2210) (.color 2 n2210 n578))) n579)
private def n2440 : Certificate := (.edge 2 (.edge 4 (.edge 16 n8 (.color 11 n2424 n2424)) n1464) n1223)
private def n2454 : Certificate := (.edge 4 n8 (.edge 6 (.edge 8 n1103 (.color 12 (.color 18 n267 n2025) (.color 18 n2025 n270))) (.edge 14 (.edge 19 n77 n1464) (.color 0 n138 n138))))
private def n2455 : Certificate := (.color 6 n1239 n1239)
private def n2463 : Certificate := (.edge 4 (.edge 16 n8 (.color 6 n2424 n2424)) n250)
private def n2465 : Certificate := (.color 4 (.witness 76) (.color 5 (.witness 50) (.witness 77)))
private def n2466 : Certificate := (.color 4 (.color 5 (.witness 50) (.witness 77)) (.witness 51))
private def n2467 : Certificate := (.color 0 n2465 n2466)
private def n2472 : Certificate := (.edge 4 (.edge 16 n8 n2424) (.color 0 (.color 2 n1735 n2164) (.color 2 n2164 n1738)))
private def n2479 : Certificate := (.color 16 (.witness 21) (.witness 106))
private def n2488 : Certificate := (.edge 20 (.edge 4 n484 (.edge 13 (.edge 14 n36 (.edge 18 (.edge 12 n106 (.edge 19 n129 (.edge 16 n2381 n2384))) (.edge 11 (.edge 16 n331 (.edge 12 n2393 n2396)) (.color 0 (.color 6 n29 n24) (.color 6 n29 n24))))) (.edge 18 (.edge 19 n129 (.edge 15 (.edge 16 n110 (.edge 12 n2409 n2412)) (.color 0 (.color 6 n1218 n2415) (.color 6 n2415 n1221)))) (.edge 12 (.edge 6 (.edge 8 n1103 n2292) (.color 11 n2292 n2292)) (.witness 53))))) (.edge 12 (.edge 11 (.edge 15 n486 (.edge 13 (.edge 16 n331 (.edge 18 n106 (.color 8 n2424 n2424))) (.edge 6 (.edge 8 n1103 (.edge 14 n2428 n2434)) (.edge 14 (.edge 19 n77 n2440) n138)))) (.edge 18 (.edge 13 n106 (.edge 16 (.edge 15 n110 (.edge 2 n2454 n2455)) (.color 6 n2424 n2424))) (.edge 6 (.edge 8 n1103 (.edge 14 (.edge 19 n77 n1953) (.edge 2 n2463 n2467))) (.edge 14 (.edge 19 n77 (.edge 2 n2472 n1916)) n534)))) (.edge 16 (.edge 2 (.edge 4 n8 (.color 13 n2479 n2479)) (.color 11 (.color 15 n590 n2479) (.color 15 n2479 n591))) (.witness 21))))
private def n2496 : Certificate := (.edge 6 (.edge 8 n1103 (.color 0 (.color 6 (.witness 120) (.color 10 (.witness 5) (.witness 122))) (.color 6 (.color 10 (.witness 5) (.witness 122)) (.witness 7)))) (.color 0 (.witness 120) (.witness 7)))
private def n2502 : Certificate := (.color 0 (.color 2 (.witness 36) n1695) (.color 2 n1695 (.witness 91)))
private def n2505 : Certificate := (.color 2 (.witness 38) (.witness 89))
private def n2518 : Certificate := (.edge 4 n8 (.edge 15 (.edge 18 n110 (.edge 17 (.edge 20 n44 (.color 0 (.witness 12) (.witness 115))) (.color 6 n2292 n2292))) (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459))))
private def n2523 : Certificate := (.edge 15 (.edge 18 n110 (.color 4 (.color 16 n456 n1639) (.color 16 n1639 n459))) (.edge 17 (.edge 20 n44 n2455) (.color 0 (.witness 36) (.witness 91))))
private def n2529 : Certificate := (.color 4 (.witness 14) (.witness 113))
private def n2541 : Certificate := (.edge 19 n77 (.edge 11 (.edge 15 n486 (.edge 17 n306 (.edge 13 (.edge 16 n331 (.edge 18 n106 (.edge 20 n36 n2496))) (.edge 6 (.edge 8 n1103 (.edge 10 n1360 n2502)) (.color 0 n2505 n2505))))) (.edge 6 (.edge 8 n1103 (.edge 10 n1360 (.edge 13 (.edge 18 n106 (.edge 20 n36 n1954)) (.edge 16 (.edge 2 n2518 n2523) n199)))) (.edge 13 (.edge 18 n106 (.edge 20 n36 (.color 0 (.color 2 n1735 n2529) (.color 2 n2529 n1738)))) (.edge 16 (.edge 2 (.edge 4 n8 n224) (.color 15 n224 n224)) n78)))))
private def n2547 : Certificate := (.edge 8 (.edge 6 n1103 (.color 0 (.color 8 (.witness 108) (.color 10 (.witness 17) (.witness 110))) (.color 8 (.color 10 (.witness 17) (.witness 110)) (.witness 19)))) n161)
private def n2550 : Certificate := (.color 6 (.witness 81) (.witness 46))
private def n2554 : Certificate := (.color 2 n386 n534)
private def n2555 : Certificate := (.color 2 n534 n389)
private def n2556 : Certificate := (.color 0 n2554 n2555)
private def n2559 : Certificate := (.edge 4 n8 n285)
private def n2562 : Certificate := (.edge 17 (.edge 20 n44 n1916) (.color 0 n1176 n1176))
private def n2564 : Certificate := (.color 12 (.witness 42) (.witness 85))
private def n2570 : Certificate := (.edge 2 (.edge 4 n8 (.color 0 n2270 n2270)) n1740)
private def n2575 : Certificate := (.color 2 (.witness 50) (.witness 77))
private def n2583 : Certificate := (.edge 4 n8 (.edge 10 (.edge 19 n76 n285) (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))))
private def n2588 : Certificate := (.edge 10 (.edge 19 n76 n2562) (.edge 17 (.edge 20 n44 n1239) (.color 0 n386 n389)))
private def n2591 : Certificate := (.color 8 (.witness 69) (.witness 58))
private def n2598 : Certificate := (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 n781) (.color 8 (.color 12 n233 n605) (.color 12 n605 n232)))) n1456)
private def n2604 : Certificate := (.edge 17 (.edge 20 n44 (.color 0 n2227 n2227)) n1464)
private def n2615 : Certificate := (.edge 19 n129 (.color 0 n1585 n1585))
private def n2619 : Certificate := (.color 4 (.witness 26) (.witness 101))
private def n2628 : Certificate := (.edge 15 (.edge 11 n486 (.edge 18 (.edge 16 (.triangle 31) (.edge 13 n106 (.edge 19 (.edge 17 (.triangle 32) (.edge 20 n129 n2547)) n2550))) (.edge 8 (.edge 6 (.triangle 16) (.edge 19 (.edge 17 (.triangle 32) (.edge 10 n76 n2556)) (.edge 16 (.edge 2 n2559 n2562) n2564))) (.edge 17 (.edge 19 (.triangle 32) (.edge 16 (.edge 20 n44 n2570) (.color 6 n2564 n2564))) (.color 0 n2575 n2575))))) (.edge 8 (.edge 6 (.triangle 16) (.edge 13 (.edge 18 n106 (.edge 16 (.edge 11 n331 (.edge 2 n2583 n2588)) (.color 0 n2591 n2591))) (.edge 19 (.edge 10 n76 (.edge 20 (.edge 18 n129 n2598) (.color 0 n138 n138))) (.edge 16 (.edge 2 (.edge 4 n8 n2604) n586) n836)))) (.edge 13 (.edge 18 n106 (.edge 16 (.edge 11 n331 (.color 2 n1750 n1750)) (.witness 58))) (.edge 16 (.edge 20 (.edge 17 n44 (.edge 2 (.edge 4 n8 n2036) (.edge 18 n2615 n1872))) (.color 0 (.color 2 (.witness 100) n2619) (.color 2 n2619 (.witness 27)))) (.color 12 n1996 n1996)))))
private def n2630 : Certificate := (.color 16 (.witness 85) (.witness 42))
private def n2636 : Certificate := (.edge 10 (.edge 19 n76 (.color 11 n2630 n2630)) n1566)
private def n2645 : Certificate := (.edge 10 (.edge 14 n1360 (.color 15 n2630 n2630)) (.color 0 (.color 6 n1735 n2367) (.color 6 n2367 n1738)))
private def n2653 : Certificate := (.edge 14 n1360 (.edge 8 (.edge 19 n76 (.color 2 n2630 n2630)) n1990))
private def n2658 : Certificate := (.color 8 n567 n1402)
private def n2659 : Certificate := (.color 8 n1402 n570)
private def n2670 : Certificate := (.edge 4 n8 (.edge 8 (.edge 19 n76 (.color 8 (.color 15 n38 n205) (.color 15 n205 n37))) n2120))
private def n2676 : Certificate := (.edge 8 (.edge 19 n76 (.edge 15 (.edge 18 n110 n1916) (.color 0 n2658 n2659))) (.edge 15 (.edge 18 n110 n417) (.color 0 n567 n570)))
private def n2689 : Certificate := (.edge 2 (.edge 4 n8 (.edge 8 (.edge 10 n76 n154) n1990)) (.color 8 (.color 18 (.witness 77) (.color 19 (.witness 34) (.witness 93))) (.color 18 (.color 19 (.witness 34) (.witness 93)) (.witness 50))))
private def n2691 : Certificate := (.color 2 (.witness 34) (.witness 93))
private def n2699 : Certificate := (.edge 10 (.edge 19 n76 (.color 2 (.color 15 (.witness 34) n2630) (.color 15 n2630 (.witness 93)))) (.color 0 (.color 6 n29 n24) (.color 6 n29 n24)))
private def n2708 : Certificate := (.color 6 (.color 11 (.witness 97) n2014) (.color 11 n2014 (.witness 30)))
private def n2712 : Certificate := (.edge 2 (.edge 4 n8 n2708) (.edge 6 (.edge 14 n1360 n579) n421))
private def n2714 : Certificate := (.color 11 n590 n2479)
private def n2715 : Certificate := (.color 11 n2479 n591)
private def n2723 : Certificate := (.edge 10 (.edge 14 n1360 (.color 2 (.color 11 (.witness 34) n2630) (.color 11 n2630 (.witness 93)))) (.color 0 (.color 6 n1218 n2415) (.color 6 n2415 n1221)))
private def n2730 : Certificate := (.color 8 (.witness 72) n2079)
private def n2731 : Certificate := (.color 8 n2079 (.witness 55))
private def n2737 : Certificate := (.edge 19 n76 (.color 11 (.color 15 (.witness 34) n2630) (.color 15 n2630 (.witness 93))))
private def n2745 : Certificate := (.edge 17 (.edge 20 n44 (.edge 11 (.edge 14 n306 (.edge 13 n331 (.edge 15 (.edge 19 n83 (.color 4 n2630 n2630)) (.edge 2 (.edge 4 n8 n2227) (.edge 8 n2636 n579))))) (.edge 15 (.edge 19 n83 (.edge 18 n110 (.edge 2 (.edge 4 n8 n2270) (.edge 6 n2645 n1916)))) (.edge 2 (.edge 4 n8 (.edge 10 (.edge 6 n2653 n217) n154)) (.edge 10 (.edge 6 (.edge 14 n1360 n1402) (.color 0 n2658 n2659)) (.witness 29)))))) (.edge 13 (.edge 11 n331 (.edge 14 (.edge 20 n36 (.edge 10 (.edge 6 n1360 (.edge 2 n2670 n2676)) (.color 2 (.color 15 n590 n2479) (.color 15 n2479 n591)))) (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 n2689) (.color 0 n2691 n2691))) (.edge 2 (.edge 4 n8 (.edge 8 n2699 n250)) n1176)))) (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 (.edge 10 (.edge 8 n76 n2712) (.color 2 n2714 n2715))) (.edge 2 (.edge 4 n8 (.edge 6 n2723 n1464)) n1585))) (.edge 2 (.edge 4 n8 (.edge 10 (.edge 6 (.edge 14 n1360 n2079) (.color 0 n2730 n2731)) (.witness 53))) (.edge 10 (.edge 6 (.edge 14 n1360 (.edge 8 n2737 n1711)) (.color 0 n745 n745)) n399)))))
private def n2750 : Certificate := (.edge 20 (.edge 13 n36 n426) (.color 0 (.color 2 n567 n568) (.color 2 n568 n570)))
private def n2757 : Certificate := (.color 14 (.witness 42) (.witness 85))
private def n2758 : Certificate := (.color 13 n79 n2757)
private def n2759 : Certificate := (.color 13 n2757 n78)
private def n2763 : Certificate := (.color 2 (.witness 98) (.witness 29))
private def n2770 : Certificate := (.color 20 (.witness 21) (.witness 106))
private def n2776 : Certificate := (.color 19 (.witness 42) (.witness 85))
private def n2784 : Certificate := (.edge 14 (.edge 10 (.edge 6 n1360 (.edge 19 (.edge 8 n76 (.edge 17 (.edge 11 n306 (.edge 15 n83 n2750)) (.edge 20 (.edge 13 n36 n2009) n1521))) (.color 11 (.color 13 n79 n2757) (.color 13 n2757 n78)))) (.edge 17 (.edge 11 n306 (.edge 19 (.edge 15 n83 (.edge 20 (.edge 13 n36 n452) (.color 0 n2763 n2763))) (.color 6 (.color 13 n79 n2757) (.color 13 n2757 n78)))) (.color 14 (.color 19 (.witness 42) n2770) (.color 19 n2770 (.witness 85))))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 17 n2776 n2776)) (.color 15 (.color 18 (.witness 69) n2776) (.color 18 n2776 (.witness 58)))) (.witness 42)))
private def n2794 : Certificate := (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 (.witness 121) (.witness 6)))) (.witness 6))
private def n2799 : Certificate := (.color 6 (.witness 120) (.witness 7))
private def n2806 : Certificate := (.edge 17 n306 (.edge 19 n77 (.edge 20 n36 (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 4 n7 (.edge 5 n11 n2794)))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 n2799)) (.witness 7))))))
private def n2807 : Certificate := (.color 9 (.witness 68) (.witness 59))
private def n2814 : Certificate := (.edge 8 (.edge 19 n76 (.color 5 n938 n938)) (.color 7 n1076 n1077))
private def n2825 : Certificate := (.edge 3 (.edge 19 n295 n1781) (.color 2 n2345 n2346))
private def n2834 : Certificate := (.color 13 (.witness 27) (.witness 100))
private def n2840 : Certificate := (.edge 3 n295 (.edge 8 n76 (.edge 20 (.edge 4 n484 n2807) (.color 11 (.color 12 n567 n2834) (.color 12 n2834 n570)))))
private def n2841 : Certificate := (.color 12 (.witness 43) (.witness 84))
private def n2845 : Certificate := (.color 11 (.witness 112) (.witness 15))
private def n2846 : Certificate := (.edge 20 (.edge 4 n484 (.edge 9 n35 (.color 11 n2841 n2841))) n2845)
private def n2849 : Certificate := (.color 5 (.witness 56) (.witness 71))
private def n2850 : Certificate := (.color 4 n637 n2849)
private def n2851 : Certificate := (.color 4 n2849 n639)
private def n2852 : Certificate := (.color 3 n2850 n2851)
private def n2855 : Certificate := (.color 11 (.witness 51) (.witness 76))
private def n2858 : Certificate := (.color 12 (.witness 104) (.witness 23))
private def n2860 : Certificate := (.edge 20 (.edge 4 n484 (.edge 9 n35 n2855)) (.color 11 n2858 n2858))
private def n2862 : Certificate := (.color 2 n2850 n2851)
private def n2865 : Certificate := (.color 20 (.witness 7) (.witness 120))
private def n2871 : Certificate := (.color 10 (.witness 56) (.witness 71))
private def n2880 : Certificate := (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 4 n7 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 n2807 n2807))) (.edge 10 (.edge 7 (.edge 17 n305 n2814) (.color 8 n1076 n1077)) n639))))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 9 n1247 (.edge 5 (.edge 2 (.edge 17 n12 n2825) (.color 3 n2345 n2346)) n242)))) (.edge 5 (.edge 17 (.edge 2 n12 (.edge 10 (.edge 7 n305 (.edge 19 n2840 n2846)) (.color 3 (.color 4 n637 n2849) (.color 4 n2849 n639)))) (.edge 19 (.edge 3 n295 (.edge 10 (.edge 8 n76 n2860) (.color 2 n2850 n2851))) (.color 5 (.color 10 n1454 n2865) (.color 10 n2865 n1455)))) (.edge 10 (.edge 7 (.edge 17 n305 n2871) (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1454))))
private def n2885 : Certificate := (.color 9 (.witness 89) (.color 10 (.witness 36) (.witness 91)))
private def n2886 : Certificate := (.color 9 (.color 10 (.witness 36) (.witness 91)) (.witness 38))
private def n2887 : Certificate := (.color 6 n2885 n2886)
private def n2893 : Certificate := (.edge 8 (.edge 18 n105 (.color 4 n875 n875)) (.color 7 n875 n875))
private def n2904 : Certificate := (.edge 3 (.edge 18 n9 n1695) (.color 2 n1695 n1695))
private def n2913 : Certificate := (.color 14 (.witness 27) (.witness 100))
private def n2919 : Certificate := (.edge 3 n9 (.edge 8 n105 (.edge 20 (.edge 5 n484 n875) (.color 11 (.color 12 n567 n2913) (.color 12 n2913 n570)))))
private def n2920 : Certificate := (.color 12 (.witness 75) (.witness 52))
private def n2924 : Certificate := (.edge 20 (.edge 5 n484 (.edge 10 n35 (.color 11 n2920 n2920))) n2845)
private def n2927 : Certificate := (.color 4 (.witness 88) (.witness 39))
private def n2928 : Certificate := (.color 3 n2927 n2927)
private def n2931 : Certificate := (.color 11 (.witness 83) (.witness 44))
private def n2934 : Certificate := (.edge 20 (.edge 5 n484 (.edge 10 n35 n2931)) (.color 11 n2858 n2858))
private def n2944 : Certificate := (.color 9 (.witness 88) (.witness 39))
private def n2946 : Certificate := (.color 8 n2944 n2944)
private def n2951 : Certificate := (.edge 1 (.edge 2 n2 (.edge 3 n4 (.edge 5 n11 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.color 6 n2885 n2886))) (.edge 9 (.edge 7 (.edge 16 n330 n2893) (.color 8 n875 n875)) (.witness 38)))))) (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 10 n1360 (.edge 4 (.edge 2 (.edge 16 n8 n2904) (.color 3 n1695 n1695)) (.witness 37))))) (.edge 4 (.edge 16 (.edge 2 n8 (.edge 9 (.edge 7 n330 (.edge 18 n2919 n2924)) n2928)) (.edge 18 (.edge 3 n9 (.edge 9 (.edge 8 n105 n2934) (.color 2 n2927 n2927))) (.color 4 (.color 9 n1218 n2865) (.color 9 n2865 n1221)))) (.edge 9 (.edge 7 (.edge 16 n330 n2944) n2946) n1221))))
private def n2954 : Certificate := (.color 20 (.witness 27) (.witness 100))
private def n2958 : Certificate := (.edge 10 n35 (.color 17 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91))))
private def n2961 : Certificate := (.color 18 (.witness 68) n2954)
private def n2962 : Certificate := (.color 18 n2954 (.witness 59))
private def n2964 : Certificate := (.edge 16 (.edge 17 n44 (.color 10 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.color 4 n2961 n2962))
private def n2970 : Certificate := (.edge 16 (.edge 17 n44 (.color 5 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.color 9 n2961 n2962))
private def n2984 : Certificate := (.edge 18 (.edge 8 n105 (.color 5 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.edge 4 (.edge 5 n484 (.color 1 (.color 11 n386 n2920) (.color 11 n2920 n389))) n782))
private def n2990 : Certificate := (.edge 19 n129 (.edge 4 (.edge 5 n484 (.color 1 n2931 n2931)) (.color 1 (.color 11 n456 n821) (.color 11 n821 n459))))
private def n2992 : Certificate := (.color 1 n1191 n1191)
private def n3002 : Certificate := (.edge 19 (.edge 8 n76 (.color 4 n2961 n2962)) (.edge 4 (.edge 5 n484 (.color 1 n836 n836)) (.color 1 (.color 11 n429 n2841) (.color 11 n2841 n432))))
private def n3008 : Certificate := (.edge 8 (.edge 10 n76 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 1 n2855 n2855))
private def n3015 : Certificate := (.color 1 (.witness 120) (.witness 7))
private def n3018 : Certificate := (.edge 10 (.edge 17 n305 (.edge 19 n76 n3015)) n2992)
private def n3020 : Certificate := (.color 7 (.witness 100) (.witness 27))
private def n3023 : Certificate := (.color 7 (.color 8 (.witness 100) n999) (.color 8 n999 (.witness 27)))
private def n3025 : Certificate := (.color 8 (.witness 100) (.witness 27))
private def n3029 : Certificate := (.edge 3 n4 (.edge 6 (.edge 7 n1102 (.edge 8 n1103 (.edge 20 (.edge 4 (.edge 5 n484 (.edge 9 n2958 n2964)) (.edge 9 (.edge 10 n35 n2970) (.color 16 n2961 n2962))) n578))) (.edge 20 (.edge 9 (.edge 10 n35 (.edge 16 (.edge 7 n330 (.edge 17 n44 n2984)) (.edge 18 (.edge 8 n105 n2990) n2992))) (.edge 17 (.edge 16 n44 (.edge 10 (.edge 7 n305 n3002) (.color 4 n697 n698))) (.edge 19 (.edge 18 n129 (.edge 4 n1208 n3008)) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 n3018) n3020)) n3023) n3025))))
private def n3035 : Certificate := (.edge 18 (.edge 3 n9 (.color 10 (.color 19 (.witness 36) n2954) (.color 19 n2954 (.witness 91)))) (.edge 9 (.edge 10 n35 (.color 6 (.color 11 n386 n2920) (.color 11 n2920 n389))) n1872))
private def n3044 : Certificate := (.edge 19 n129 (.edge 9 (.edge 10 n35 (.color 6 n2931 n2931)) (.color 6 (.color 11 n79 n2564) (.color 11 n2564 n78))))
private def n3054 : Certificate := (.edge 19 (.edge 3 n295 (.color 9 n2961 n2962)) (.edge 9 (.edge 10 n35 n1830) (.color 6 (.color 11 n429 n2841) (.color 11 n2841 n432))))
private def n3059 : Certificate := (.edge 5 n295 (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242)))
private def n3065 : Certificate := (.edge 9 (.edge 10 n35 (.color 6 (.color 11 n29 n2292) (.color 11 n2292 n24))) (.color 6 n2855 n2855))
private def n3071 : Certificate := (.color 6 (.color 9 (.witness 88) (.color 10 (.witness 37) (.witness 90))) (.color 9 (.color 10 (.witness 37) (.witness 90)) (.witness 39)))
private def n3079 : Certificate := (.color 2 (.color 3 n577 n2619) (.color 3 n2619 n578))
private def n3080 : Certificate := (.edge 5 (.edge 17 n12 (.edge 19 n295 n2799)) n3079)
private def n3082 : Certificate := (.color 2 (.witness 100) (.witness 27))
private def n3089 : Certificate := (.color 3 (.witness 100) (.witness 27))
private def n3093 : Certificate := (.edge 7 n1102 (.edge 8 (.triangle 16) (.edge 20 (.edge 4 (.edge 5 n484 (.edge 16 (.edge 2 n8 (.edge 17 n44 n3035)) (.edge 18 (.edge 3 n9 n3044) (.color 6 n2071 n2071)))) (.edge 17 (.edge 16 n44 (.edge 5 (.edge 2 n12 n3054) (.color 9 n2034 n2035))) (.edge 19 (.edge 18 n129 (.edge 3 n3059 n3065)) n3071))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 3 (.edge 18 n9 n3080) n3082)) (.color 2 (.color 3 (.witness 100) n2210) (.color 3 n2210 (.witness 27)))) n3089))))
private def n3102 : Certificate := (.edge 7 n330 (.edge 18 (.edge 3 n9 (.edge 8 n105 (.color 12 (.color 18 (.witness 75) (.color 19 (.witness 36) (.witness 91))) (.color 18 (.color 19 (.witness 36) (.witness 91)) (.witness 52))))) (.color 11 n386 n389)))
private def n3104 : Certificate := (.edge 19 n129 n1395)
private def n3106 : Certificate := (.color 16 (.witness 71) (.witness 56))
private def n3111 : Certificate := (.edge 8 (.edge 10 (.edge 19 n76 n1395) (.color 7 (.color 11 n386 n3106) (.color 11 n3106 n389))) n1469)
private def n3116 : Certificate := (.color 18 (.witness 71) (.witness 56))
private def n3120 : Certificate := (.edge 10 n35 (.color 8 (.color 12 n182 n3116) (.color 12 n3116 n185)))
private def n3123 : Certificate := (.edge 7 (.edge 10 (.edge 17 n305 n2505) (.color 8 (.color 12 n182 n3116) (.color 12 n3116 n185))) n836)
private def n3127 : Certificate := (.color 8 n243 n2871)
private def n3128 : Certificate := (.color 8 n2871 n242)
private def n3129 : Certificate := (.color 7 n3127 n3128)
private def n3135 : Certificate := (.edge 19 n129 n2415)
private def n3139 : Certificate := (.edge 3 (.edge 5 (.edge 19 n295 n2415) (.color 2 (.color 11 n386 n3106) (.color 11 n3106 n389))) n781)
private def n3147 : Certificate := (.edge 2 (.edge 5 (.edge 17 n12 (.color 7 (.witness 37) (.witness 90))) (.color 3 (.color 12 n182 n3116) (.color 12 n3116 n185))) n1347)
private def n3158 : Certificate := (.edge 2 n12 (.edge 3 n295 (.color 7 (.color 8 (.witness 68) n938) (.color 8 n938 (.witness 59)))))
private def n3161 : Certificate := (.color 17 (.witness 39) (.witness 88))
private def n3162 : Certificate := (.color 10 n3161 n3161)
private def n3164 : Certificate := (.color 11 n429 n3161)
private def n3165 : Certificate := (.color 11 n3161 n432)
private def n3170 : Certificate := (.color 19 (.witness 39) (.witness 88))
private def n3171 : Certificate := (.color 10 n3170 n3170)
private def n3173 : Certificate := (.color 12 (.witness 72) n3170)
private def n3174 : Certificate := (.color 12 n3170 (.witness 55))
private def n3182 : Certificate := (.color 19 (.witness 7) (.witness 120))
private def n3185 : Certificate := (.color 5 (.color 10 n1454 n3182) (.color 10 n3182 n1455))
private def n3193 : Certificate := (.edge 7 n305 (.edge 8 (.edge 19 n76 (.edge 9 (.edge 18 n105 (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n836)) n3082))
private def n3196 : Certificate := (.color 4 (.color 9 (.witness 24) n3116) (.color 9 n3116 (.witness 103)))
private def n3201 : Certificate := (.color 8 (.color 12 n1334 n3182) (.color 12 n3182 n1337))
private def n3202 : Certificate := (.edge 18 n105 n3201)
private def n3204 : Certificate := (.edge 10 (.edge 19 n76 (.color 2 n2927 n2927)) n138)
private def n3206 : Certificate := (.color 11 (.witness 19) (.witness 108))
private def n3215 : Certificate := (.edge 10 n76 (.edge 9 (.edge 18 n105 (.edge 7 (.edge 16 n330 n2150) n781)) n138))
private def n3217 : Certificate := (.color 18 (.witness 72) n3170)
private def n3218 : Certificate := (.color 18 n3170 (.witness 55))
private def n3221 : Certificate := (.edge 7 (.edge 9 (.edge 16 n330 n3206) (.color 12 n3217 n3218)) n3082)
private def n3226 : Certificate := (.edge 18 n105 n2871)
private def n3229 : Certificate := (.color 10 (.witness 24) (.witness 103))
private def n3237 : Certificate := (.edge 10 n76 n357)
private def n3240 : Certificate := (.color 5 (.color 10 (.witness 24) n3161) (.color 10 n3161 (.witness 103)))
private def n3248 : Certificate := (.edge 7 (.edge 9 (.edge 16 n330 (.edge 10 (.edge 17 n305 (.color 7 n2944 n2944)) n1347)) n3240) n3089)
private def n3257 : Certificate := (.edge 7 (.edge 17 n305 (.edge 9 (.edge 16 n330 (.color 7 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1469)) n3089)
private def n3259 : Certificate := (.color 9 (.witness 24) n3106)
private def n3260 : Certificate := (.color 9 n3106 (.witness 103))
private def n3267 : Certificate := (.color 7 (.color 11 n1735 (.color 17 (.witness 7) (.witness 120))) (.color 11 (.color 17 (.witness 7) (.witness 120)) n1738))
private def n3269 : Certificate := (.edge 17 n305 n2928)
private def n3276 : Certificate := (.edge 10 (.edge 17 n305 n3201) n1191)
private def n3284 : Certificate := (.edge 20 (.edge 4 (.edge 5 n484 (.edge 16 (.edge 17 n44 (.edge 2 n8 (.edge 9 (.edge 10 n35 n3102) (.edge 18 n3104 n3111)))) (.edge 18 (.edge 19 n129 (.edge 3 n9 (.edge 9 n3120 n3123))) (.edge 10 (.edge 9 n35 (.color 7 n3127 n3128)) n1454)))) (.edge 9 (.edge 10 n35 (.edge 16 (.edge 17 n44 (.edge 7 n330 (.edge 18 n3135 n3139))) (.edge 18 (.edge 19 n129 (.edge 8 n105 n3147)) (.color 2 (.color 3 n637 n2849) (.color 3 n2849 n639))))) (.edge 17 (.edge 16 n44 (.edge 19 (.edge 18 n129 (.edge 5 n3158 n3129)) (.edge 2 (.edge 5 n12 n3162) (.color 7 n3164 n3165)))) (.edge 19 (.edge 18 n129 (.edge 3 (.edge 5 n295 n3171) (.color 8 n3173 n3174))) (.witness 39))))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 17 n12 n3185) n2871)) (.edge 17 (.edge 5 n12 (.edge 10 n3193 n3196)) (.edge 8 (.edge 9 n3202 n3204) n3206)))) (.edge 5 (.edge 17 n12 (.edge 19 (.edge 3 n295 (.edge 8 n3215 n3221)) n2944)) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 n3226 n1299)) (.color 7 (.color 8 n165 n3229) (.color 8 n3229 n164))) n2227))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 (.edge 19 n3237 n3240)) (.edge 5 (.edge 19 n295 n3248) n1299))) (.edge 19 (.edge 5 n295 (.edge 10 (.edge 8 n76 n3257) (.color 4 n3259 n3260))) (.edge 7 (.edge 9 (.edge 16 n330 n3267) (.edge 10 n3269 n357)) n2845))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 8 (.edge 18 n105 n3276) n3020)) n3023) n3025))))
private def n3293 : Certificate := (.edge 15 (.edge 3 n5 (.edge 8 n485 (.color 15 (.witness 103) (.witness 24)))) (.witness 24))
private def n3297 : Certificate := (.color 2 (.witness 116) (.witness 11))
private def n3301 : Certificate := (.edge 18 n105 (.color 3 n2227 n2227))
private def n3302 : Certificate := (.color 6 n2227 n2227)
private def n3310 : Certificate := (.color 7 (.witness 116) (.witness 11))
private def n3313 : Certificate := (.color 1 n357 n357)
private def n3322 : Certificate := (.color 11 (.witness 99) (.witness 28))
private def n3328 : Certificate := (.color 16 (.witness 84) (.witness 43))
private def n3330 : Certificate := (.edge 19 (.edge 5 n295 (.edge 10 n76 (.color 1 (.color 6 (.witness 24) n3322) (.color 6 n3322 (.witness 103))))) (.color 11 n3328 n3328))
private def n3332 : Certificate := (.color 1 n3089 n3089)
private def n3335 : Certificate := (.color 19 (.witness 11) (.witness 116))
private def n3343 : Certificate := (.edge 2 (.edge 4 n8 (.edge 5 n12 (.edge 1 n2 (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 6 n1102 n3293))) (.edge 15 (.edge 18 n110 (.edge 19 n83 n3297)) (.edge 8 (.edge 9 n3301 n3302) n164)))))) (.edge 7 (.edge 9 n330 (.edge 10 n305 (.edge 6 n1102 (.edge 15 (.edge 18 n110 (.edge 19 n83 n3310)) (.edge 3 (.edge 4 n1481 n3313) (.witness 25)))))) (.edge 15 (.edge 18 n110 (.edge 19 n83 (.witness 11))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 n3330) n3332)) (.color 3 (.color 8 n577 n3335) (.color 8 n3335 n578))) n3025))))
private def n3346 : Certificate := (.color 18 (.witness 72) (.witness 55))
private def n3353 : Certificate := (.edge 8 (.edge 10 n76 (.color 14 n3170 n3170)) (.color 3 n3217 n3218))
private def n3364 : Certificate := (.edge 8 (.edge 19 n76 (.color 5 n2079 n2079)) (.color 6 n2080 n2081))
private def n3379 : Certificate := (.edge 18 n129 (.edge 3 (.edge 5 n295 (.edge 6 (.edge 14 n1360 (.color 2 (.color 11 (.witness 50) n1750) (.color 11 n1750 (.witness 77)))) n234)) (.color 6 (.witness 72) (.witness 55))))
private def n3381 : Certificate := (.edge 5 n295 n2708)
private def n3383 : Certificate := (.color 16 (.witness 23) (.witness 104))
private def n3387 : Certificate := (.edge 6 (.edge 14 n1360 n3082) (.color 2 (.color 11 n567 n3383) (.color 11 n3383 n570)))
private def n3393 : Certificate := (.edge 14 n1360 (.edge 8 (.edge 18 n105 n3297) (.color 2 (.color 3 n577 n2210) (.color 3 n2210 n578))))
private def n3396 : Certificate := (.color 6 (.witness 88) (.witness 39))
private def n3402 : Certificate := (.edge 5 n295 (.edge 8 (.edge 9 n105 (.color 6 n3322 n3322)) n2708))
private def n3403 : Certificate := (.color 8 n2207 n2207)
private def n3406 : Certificate := (.color 6 n2415 n2415)
private def n3408 : Certificate := (.color 2 n1826 n1826)
private def n3413 : Certificate := (.edge 1 n2 (.edge 7 (.edge 9 n330 (.edge 6 n1102 (.edge 15 (.edge 3 n5 (.edge 8 n485 (.color 15 n3346 n3346))) (.edge 19 (.edge 3 (.edge 5 n295 n3353) (.color 8 n3217 n3218)) n1221)))) (.edge 15 (.edge 18 n110 (.edge 3 n5 (.edge 10 (.edge 6 (.edge 14 n1360 n3364) (.color 8 n2080 n2081)) (.witness 53)))) (.edge 10 (.edge 19 (.edge 8 n76 (.edge 20 (.edge 9 n35 n3379) (.edge 3 n3381 n3387))) (.edge 9 (.edge 20 n35 (.edge 6 n3393 n2946)) n3396)) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 n3402 n3403)) n3406) n3408)))))
private def n3416 : Certificate := (.edge 3 n1499 (.color 1 n1500 n1501))
private def n3427 : Certificate := (.color 7 (.color 8 (.witness 72) (.witness 55)) (.color 8 (.witness 72) (.witness 55)))
private def n3429 : Certificate := (.edge 18 n129 (.edge 1 (.edge 14 n11 (.edge 8 (.edge 10 n76 (.color 7 (.color 11 n29 n687) (.color 11 n687 n24))) (.color 1 (.witness 72) (.witness 55)))) n3427))
private def n3431 : Certificate := (.edge 14 n11 n3023)
private def n3434 : Certificate := (.edge 8 (.edge 10 n76 n1234) (.color 7 (.color 11 n567 n3383) (.color 11 n3383 n570)))
private def n3440 : Certificate := (.edge 14 n11 (.edge 3 (.edge 18 n9 n3310) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))
private def n3443 : Certificate := (.color 1 (.witness 88) (.witness 39))
private def n3449 : Certificate := (.edge 4 n9 (.edge 8 (.edge 10 n76 (.color 1 n3322 n3322)) n1007))
private def n3450 : Certificate := (.color 8 (.color 18 n233 n605) (.color 18 n605 n232))
private def n3453 : Certificate := (.color 1 n1395 n1395)
private def n3460 : Certificate := (.edge 9 n330 (.edge 6 n1102 (.edge 15 (.edge 18 n110 (.edge 8 n485 (.edge 5 (.edge 1 (.edge 14 n11 n3416) (.color 3 n1500 n1501)) n232))) (.edge 5 (.edge 19 (.edge 3 n295 (.edge 20 (.edge 4 n484 n3429) (.edge 1 n3431 n3434))) (.edge 4 (.edge 20 n484 (.edge 1 n3440 n2928)) n3443)) (.edge 18 (.edge 19 (.edge 20 n129 (.edge 3 n3449 n3450)) n3453) (.color 7 n745 n745))))))
private def n3461 : Certificate := (.color 18 (.witness 75) (.witness 52))
private def n3465 : Certificate := (.edge 10 n76 (.color 9 (.color 16 (.witness 20) n3461) (.color 16 n3461 (.witness 107))))
private def n3469 : Certificate := (.edge 6 (.edge 10 (.edge 14 n1360 n166) (.color 3 n3461 n3461)) n1086)
private def n3476 : Certificate := (.edge 1 (.edge 5 (.edge 14 n11 n1565) (.color 8 n3461 n3461)) n2351)
private def n3480 : Certificate := (.edge 5 n11 (.color 10 n2913 n2913))
private def n3483 : Certificate := (.color 6 (.color 11 n567 n2913) (.color 11 n2913 n570))
private def n3496 : Certificate := (.edge 1 n11 (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 9 n105 n2351) n1695)) (.edge 8 (.edge 9 n105 n2927) (.color 11 n567 n570))))
private def n3506 : Certificate := (.edge 14 (.edge 6 n1360 (.edge 1 (.edge 5 n11 n1086) n2944)) n3332)
private def n3514 : Certificate := (.edge 6 (.edge 10 n1360 (.color 3 (.color 8 (.witness 36) n3461) (.color 8 n3461 (.witness 91)))) n3443)
private def n3517 : Certificate := (.color 11 (.witness 35) (.witness 92))
private def n3532 : Certificate := (.edge 8 n76 (.edge 20 (.edge 4 n484 (.color 9 (.witness 72) (.witness 55))) (.color 11 (.color 15 n567 n3383) (.color 15 n3383 n570))))
private def n3534 : Certificate := (.color 15 (.witness 39) (.witness 88))
private def n3537 : Certificate := (.edge 4 n484 (.edge 9 n35 (.color 11 n3534 n3534)))
private def n3541 : Certificate := (.color 5 (.witness 52) (.witness 75))
private def n3544 : Certificate := (.color 3 (.color 4 n267 n3541) (.color 4 n3541 n270))
private def n3551 : Certificate := (.edge 4 n484 (.edge 9 n35 (.color 1 (.color 6 (.witness 72) n2855) (.color 6 n2855 (.witness 55)))))
private def n3552 : Certificate := (.color 15 (.witness 100) (.witness 27))
private def n3553 : Certificate := (.color 11 n3552 n3552)
private def n3559 : Certificate := (.color 20 (.witness 11) (.witness 116))
private def n3569 : Certificate := (.color 8 (.color 9 n233 (.color 10 (.witness 52) (.witness 75))) (.color 9 (.color 10 (.witness 52) (.witness 75)) n232))
private def n3573 : Certificate := (.edge 18 (.edge 15 n110 (.edge 19 (.edge 20 n129 (.edge 3 (.edge 5 n295 (.edge 4 n9 (.edge 8 n3465 n3469))) (.edge 8 (.edge 10 n76 (.edge 9 n105 n3476)) (.edge 14 (.edge 1 n3480 n3483) n578)))) (.edge 4 (.edge 3 n9 (.edge 5 (.edge 20 n484 (.edge 14 n3496 n3025)) (.edge 9 (.edge 8 n105 n2887) n1585))) (.edge 9 (.edge 8 n105 (.edge 10 (.edge 20 n35 n3506) n193)) (.edge 14 (.edge 1 (.edge 5 n11 n3514) n3396) (.color 1 (.color 6 n1218 n3517) (.color 6 n3517 n1221))))))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 10 (.edge 6 n1360 (.edge 19 (.edge 3 n295 n3532) (.edge 20 n3537 n2845))) n3544)) (.edge 19 (.edge 3 n295 (.edge 10 (.edge 8 n76 (.edge 20 n3551 n3553)) (.color 1 (.color 4 n267 n3541) (.color 4 n3541 n270)))) (.color 5 (.color 10 (.witness 52) n3559) (.color 10 n3559 (.witness 75))))) (.edge 10 (.edge 6 (.edge 14 n1360 (.color 10 (.witness 52) (.witness 75))) n3569) (.witness 52))))
private def n3579 : Certificate := (.color 18 (.witness 75) (.color 20 (.witness 20) (.witness 107)))
private def n3580 : Certificate := (.color 18 (.color 20 (.witness 20) (.witness 107)) (.witness 52))
private def n3584 : Certificate := (.color 9 n3461 n3461)
private def n3587 : Certificate := (.edge 9 n105 (.color 4 n3461 n3461))
private def n3588 : Certificate := (.color 15 n3461 n3461)
private def n3598 : Certificate := (.edge 9 (.edge 18 n105 (.color 3 n777 n777)) (.color 7 n777 n777))
private def n3609 : Certificate := (.edge 20 n129 (.edge 3 (.edge 4 n9 (.color 7 (.witness 20) (.witness 107))) (.edge 7 (.edge 15 n485 (.color 1 (.color 11 n590 n1026) (.color 11 n1026 n591))) n148)))
private def n3612 : Certificate := (.color 14 (.witness 43) (.witness 84))
private def n3617 : Certificate := (.edge 4 n9 (.edge 7 (.edge 15 n485 n3443) (.color 1 (.color 11 n429 n3612) (.color 11 n3612 n432))))
private def n3621 : Certificate := (.edge 20 n35 n3015)
private def n3623 : Certificate := (.edge 15 n485 (.edge 9 n3621 n3453))
private def n3626 : Certificate := (.color 7 (.witness 52) (.witness 75))
private def n3630 : Certificate := (.edge 4 n9 (.color 9 (.color 18 n233 n468) (.color 18 n468 n232)))
private def n3632 : Certificate := (.edge 9 (.edge 10 n35 (.color 1 n2931 n2931)) n1416)
private def n3635 : Certificate := (.color 1 (.color 3 n1334 n1420) (.color 3 n1420 n1337))
private def n3642 : Certificate := (.edge 2 n2 (.edge 6 (.edge 10 n1360 (.edge 7 n1102 (.edge 13 (.edge 4 n7 (.edge 9 (.triangle 17) (.color 13 n3579 n3580))) (.edge 18 (.edge 3 (.edge 4 n9 n3584) (.edge 8 n3587 n3588)) (.witness 52))))) (.edge 13 (.edge 20 (.triangle 30) (.edge 4 n7 (.edge 8 (.edge 7 (.edge 15 n485 n3598) n777) (.witness 22)))) (.edge 8 (.edge 18 (.edge 9 n105 (.edge 19 (.edge 10 n76 n3609) (.edge 3 n3617 n1416))) (.edge 10 (.edge 19 n76 (.edge 7 n3623 n3569)) n3626)) (.edge 18 (.edge 20 (.edge 19 n129 (.edge 3 n3630 n3632)) (.color 1 (.color 3 n1334 n1420) (.color 3 n1420 n1337))) (.color 7 n749 n749))))))
private def n3646 : Certificate := (.edge 4 (.edge 18 n9 n1704) (.color 2 n1704 n1704))
private def n3661 : Certificate := (.edge 20 n129 (.edge 2 (.edge 15 n5 (.edge 8 (.edge 9 n105 (.color 2 (.witness 20) (.witness 107))) n2708)) (.color 6 (.color 8 (.witness 105) (.color 9 (.witness 20) (.witness 107))) (.color 8 (.color 9 (.witness 20) (.witness 107)) (.witness 22)))))
private def n3663 : Certificate := (.edge 15 n5 n3406)
private def n3666 : Certificate := (.edge 8 (.edge 9 n105 (.color 6 (.color 11 n429 n3612) (.color 11 n3612 n432))) n1830)
private def n3672 : Certificate := (.edge 15 n5 (.edge 4 (.edge 20 n484 n2799) n3408))
private def n3675 : Certificate := (.color 2 (.witness 52) (.witness 75))
private def n3683 : Certificate := (.edge 5 n484 (.edge 8 (.edge 9 n105 (.color 6 (.color 11 n79 n2757) (.color 11 n2757 n78))) (.color 6 n2931 n2931)))
private def n3686 : Certificate := (.color 6 (.color 8 n1334 n2135) (.color 8 n2135 n1337))
private def n3694 : Certificate := (.edge 10 n1360 (.edge 7 n1102 (.edge 13 (.edge 20 n36 (.edge 9 n1247 (.edge 3 (.edge 2 (.edge 15 n5 n3646) n1704) (.witness 21)))) (.edge 3 (.edge 18 (.edge 4 n9 (.edge 19 (.edge 5 n295 n3661) (.edge 2 n3663 n3666))) (.edge 5 (.edge 19 n295 (.edge 2 n3672 n3544)) n3675)) (.edge 18 (.edge 20 (.edge 19 n129 (.edge 4 n3683 n2412)) (.color 6 (.color 8 n1334 n2135) (.color 8 n2135 n1337))) (.color 2 (.color 4 (.witness 74) (.witness 53)) (.color 4 (.witness 74) (.witness 53))))))))
private def n3695 : Certificate := (.color 20 (.witness 23) (.witness 104))
private def n3699 : Certificate := (.edge 8 n105 (.color 10 (.color 14 n182 n3695) (.color 14 n3695 n185)))
private def n3701 : Certificate := (.color 18 (.witness 72) n3695)
private def n3702 : Certificate := (.color 18 n3695 (.witness 55))
private def n3705 : Certificate := (.edge 7 (.edge 8 (.edge 15 n485 n2505) (.color 4 n3701 n3702)) n836)
private def n3712 : Certificate := (.edge 2 (.edge 3 (.edge 15 n5 (.color 7 (.witness 37) (.witness 90))) (.color 9 n3701 n3702)) n1347)
private def n3716 : Certificate := (.edge 3 n5 (.color 8 n3534 n3534))
private def n3719 : Certificate := (.color 7 (.color 11 n429 n3534) (.color 11 n3534 n432))
private def n3733 : Certificate := (.edge 2 n5 (.edge 7 (.edge 8 n485 (.edge 9 (.edge 10 n35 n1347) (.color 3 (.witness 72) (.witness 55)))) (.edge 9 (.edge 10 n35 n1826) (.color 11 n429 n432))))
private def n3746 : Certificate := (.edge 15 (.edge 7 n485 (.edge 2 (.edge 3 n5 n836) n745)) (.color 2 (.color 3 (.witness 38) n2927) (.color 3 n2927 (.witness 89))))
private def n3754 : Certificate := (.edge 7 (.edge 8 n485 (.color 4 (.color 9 (.witness 72) n3695) (.color 9 n3695 (.witness 55)))) n3675)
private def n3764 : Certificate := (.color 13 n429 n3612)
private def n3765 : Certificate := (.color 13 n3612 n432)
private def n3768 : Certificate := (.edge 9 n105 (.edge 19 (.edge 5 n295 n777) (.color 11 n3764 n3765)))
private def n3770 : Certificate := (.color 13 (.witness 75) (.witness 52))
private def n3773 : Certificate := (.edge 5 n295 (.edge 10 n76 (.color 11 n3770 n3770)))
private def n3777 : Certificate := (.color 3 (.witness 104) (.witness 23))
private def n3781 : Certificate := (.edge 5 n295 (.edge 10 n76 n3322))
private def n3782 : Certificate := (.color 13 (.witness 88) (.witness 39))
private def n3783 : Certificate := (.color 11 n3782 n3782)
private def n3786 : Certificate := (.color 2 n3777 n3777)
private def n3794 : Certificate := (.color 8 (.witness 104) (.witness 23))
private def n3799 : Certificate := (.edge 20 (.edge 13 n36 (.edge 18 (.edge 19 n129 (.edge 4 (.edge 3 n9 (.edge 5 n484 (.edge 9 n3699 n3705))) (.edge 9 (.edge 8 n105 (.edge 10 n35 n3712)) (.edge 15 (.edge 2 n3716 n3719) (.witness 39))))) (.edge 5 (.edge 4 n484 (.edge 3 (.edge 19 n295 (.edge 15 n3733 n2944)) (.edge 10 (.edge 9 n35 n3427) n1213))) (.edge 10 (.edge 9 n35 (.edge 8 (.edge 19 n76 n3746) n234)) (.edge 15 (.edge 2 (.edge 3 n5 n3754) n3626) (.color 11 n261 n260)))))) (.edge 3 (.edge 15 (.edge 2 n5 (.edge 8 (.edge 7 n485 (.edge 18 (.edge 4 n9 n3768) (.edge 19 n3773 n2845))) n3777)) (.edge 18 (.edge 4 n9 (.edge 8 (.edge 9 n105 (.edge 19 n3781 n3783)) n3786)) (.color 3 (.color 8 n1334 n3182) (.color 8 n3182 n1337)))) (.edge 8 (.edge 7 (.edge 15 n485 n3794) n3794) n1337)))
private def n3808 : Certificate := (.edge 13 n1247 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 20 n35 n3297) n3408)) n3071))
private def n3809 : Certificate := (.color 2 n440 n441)
private def n3814 : Certificate := (.color 9 (.color 13 n1218 n2865) (.color 13 n2865 n1221))
private def n3815 : Certificate := (.edge 18 n105 n3814)
private def n3817 : Certificate := (.edge 10 (.edge 20 n35 n3786) n183)
private def n3824 : Certificate := (.edge 13 n1247 (.color 9 n2034 n2035))
private def n3827 : Certificate := (.edge 10 n35 (.color 3 n3116 n3116))
private def n3830 : Certificate := (.edge 7 (.edge 10 (.edge 17 n305 n1962) (.color 3 n3116 n3116)) n1081)
private def n3837 : Certificate := (.edge 17 n305 (.edge 19 (.edge 8 n76 (.edge 20 n129 n1962)) n3517))
private def n3838 : Certificate := (.color 13 n3116 n3116)
private def n3845 : Certificate := (.edge 8 (.edge 10 n76 (.color 6 n3322 n3322)) (.color 6 (.color 11 n38 n1983) (.color 11 n1983 n37)))
private def n3853 : Certificate := (.edge 20 n35 (.edge 8 (.edge 19 n76 n3297) n3079))
private def n3854 : Certificate := (.color 6 (.witness 56) (.witness 71))
private def n3863 : Certificate := (.edge 15 n5 (.edge 5 (.edge 19 n295 (.edge 17 n12 (.edge 4 (.edge 18 n9 (.edge 20 n484 n2799)) (.edge 6 (.edge 7 n1102 (.edge 9 n3808 n3809)) (.edge 9 (.edge 8 n3815 n3817) n3517))))) (.edge 18 (.edge 4 n9 (.edge 9 (.edge 8 n105 (.edge 6 (.edge 7 n1102 n3824) (.edge 20 n3827 n3830))) (.edge 7 (.edge 6 n1102 (.edge 10 n3837 n3838)) (.edge 19 (.edge 20 n129 n3845) n3809)))) (.edge 6 (.edge 7 n1102 (.edge 9 (.edge 13 n1247 (.edge 10 n3853 n3854)) (.color 6 n2591 n2591))) (.edge 10 (.edge 7 (.edge 17 n305 n2871) (.color 8 (.color 9 n243 n2871) (.color 9 n2871 n242))) n1454)))))
private def n3865 : Certificate := (.color 18 n1455 (.color 19 n182 n185))
private def n3866 : Certificate := (.color 18 (.color 19 n182 n185) n1454)
private def n3873 : Certificate := (.edge 20 n35 n3794)
private def n3878 : Certificate := (.edge 20 (.edge 18 n129 n2862) (.color 7 (.witness 21) (.witness 106)))
private def n3880 : Certificate := (.color 7 n3794 n3794)
private def n3882 : Certificate := (.edge 5 (.edge 20 n484 n3880) n1185)
private def n3887 : Certificate := (.color 19 n182 n3695)
private def n3888 : Certificate := (.color 19 n3695 n185)
private def n3891 : Certificate := (.color 5 n3887 n3888)
private def n3903 : Certificate := (.edge 8 n105 (.edge 19 n129 (.edge 6 (.edge 13 n1247 n2193) n183)))
private def n3907 : Certificate := (.edge 8 (.edge 10 n76 n2396) (.color 6 n2855 n2855))
private def n3913 : Certificate := (.edge 13 n1247 (.edge 10 (.edge 19 n76 n3297) (.color 2 (.color 4 n267 n270) (.color 4 n267 n270))))
private def n3916 : Certificate := (.color 10 (.witness 21) (.witness 106))
private def n3919 : Certificate := (.color 6 (.color 8 n1334 n3916) (.color 8 n3916 n1337))
private def n3921 : Certificate := (.color 6 (.witness 104) (.witness 23))
private def n3925 : Certificate := (.color 4 n2087 n2087)
private def n3931 : Certificate := (.edge 15 (.edge 17 (.edge 19 n83 (.color 6 (.color 8 n182 n2087) (.color 8 n2087 n185))) n3675) n3854)
private def n3933 : Certificate := (.color 15 (.witness 71) (.witness 56))
private def n3941 : Certificate := (.edge 6 (.edge 13 n1247 (.edge 15 (.edge 17 n83 n3675) n3854)) n3933)
private def n3948 : Certificate := (.edge 17 (.edge 19 n83 (.color 6 n2087 n2087)) n3921)
private def n3951 : Certificate := (.color 17 (.witness 23) (.witness 104))
private def n3958 : Certificate := (.edge 7 (.edge 6 n1102 (.edge 17 (.edge 10 n305 (.edge 5 n12 (.edge 15 (.edge 8 n485 (.color 15 n3865 n3866)) (.color 8 n3116 n3116)))) (.edge 8 (.edge 15 n485 (.edge 9 (.edge 18 n105 (.edge 10 n3873 n2862)) (.edge 19 (.edge 10 n76 n3878) (.edge 4 n3882 n3517)))) (.edge 20 (.edge 4 (.edge 5 n484 (.color 10 n3887 n3888)) (.edge 9 (.edge 10 n35 n3891) (.color 13 n3701 n3702))) n1337)))) (.edge 5 (.edge 17 n12 (.edge 20 (.edge 4 n484 (.edge 9 (.edge 10 n35 (.edge 18 n3903 n2396)) (.edge 19 (.edge 18 n129 n3907) n3809))) (.edge 8 (.edge 9 (.edge 18 n105 (.edge 6 n3913 n3794)) (.color 6 (.color 8 n1334 n3916) (.color 8 n3916 n1337))) n3921))) (.edge 9 (.edge 8 (.edge 18 n105 (.edge 10 (.edge 19 n76 (.edge 20 n35 n3925)) (.edge 6 (.edge 13 n1247 n3931) (.color 8 n3933 n3933)))) (.edge 20 (.edge 10 n35 (.edge 19 (.edge 18 n129 n3941) (.color 6 n182 n185))) (.edge 6 (.edge 13 n1247 (.edge 15 n3948 n3082)) (.color 10 n3951 n3951)))) (.edge 19 (.edge 8 (.edge 10 n76 (.color 17 n2776 n2776)) (.color 15 (.color 18 n243 n2776) (.color 18 n2776 n242))) (.witness 42)))))
private def n3966 : Certificate := (.edge 13 n7 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 20 n484 n3310) n3453)) (.color 1 (.color 4 n1218 n1219) (.color 4 n1219 n1221))))
private def n3967 : Certificate := (.color 4 (.color 13 n1218 n2865) (.color 13 n2865 n1221))
private def n3969 : Certificate := (.edge 3 (.edge 18 n9 n3967) n3882)
private def n3971 : Certificate := (.color 7 (.witness 84) (.witness 43))
private def n3979 : Certificate := (.edge 5 n484 (.edge 19 n129 (.edge 1 (.edge 13 n7 (.color 7 (.color 11 n79 n583) (.color 11 n583 n78))) n1185)))
private def n3983 : Certificate := (.edge 3 (.edge 5 n295 (.color 1 n3322 n3322)) n1022)
private def n3990 : Certificate := (.edge 13 n7 (.edge 3 (.edge 19 n295 n3310) n2992))
private def n3993 : Certificate := (.color 1 (.witness 56) (.witness 71))
private def n4003 : Certificate := (.edge 3 n9 (.edge 19 n129 (.edge 1 (.edge 13 n7 n1416) n1185)))
private def n4006 : Certificate := (.color 1 (.color 11 (.witness 50) n417) (.color 11 n417 (.witness 77)))
private def n4010 : Certificate := (.edge 3 (.edge 5 n295 n4006) (.color 1 n2855 n2855))
private def n4016 : Certificate := (.edge 13 n7 (.edge 5 (.edge 19 n295 n3310) n3635))
private def n4021 : Certificate := (.color 1 (.witness 104) (.witness 23))
private def n4032 : Certificate := (.edge 15 (.edge 17 (.edge 19 n83 (.color 1 (.color 3 n182 n507) (.color 3 n507 n185))) n3626) n3993)
private def n4041 : Certificate := (.edge 1 (.edge 13 n7 (.edge 15 (.edge 17 n83 n3626) n3993)) n3933)
private def n4048 : Certificate := (.edge 17 (.edge 19 n83 (.color 1 n507 n507)) n4021)
private def n4060 : Certificate := (.edge 8 (.edge 15 n485 (.edge 10 (.edge 19 n76 (.edge 17 n305 (.edge 9 (.edge 18 n105 n3621) (.edge 4 (.edge 1 n3966 n3969) n3971)))) (.edge 18 (.edge 9 n105 (.edge 4 (.edge 3 n9 (.edge 20 n3979 n1022)) (.edge 19 (.edge 20 n129 n3983) n3971))) (.edge 4 (.edge 5 (.edge 20 n484 (.edge 1 n3990 n2852)) n3993) (.color 1 n1309 n1309))))) (.edge 10 (.edge 17 n305 (.edge 20 (.edge 9 n35 (.edge 4 (.edge 5 n484 (.edge 18 n4003 n4006)) (.edge 19 (.edge 18 n129 n4010) n3971))) (.edge 3 (.edge 4 (.edge 18 n9 (.edge 1 n4016 n3777)) (.color 1 (.color 3 n1334 n1335) (.color 3 n1335 n1337))) n4021))) (.edge 4 (.edge 3 (.edge 18 n9 (.edge 5 (.edge 19 n295 (.edge 20 n484 n507)) (.edge 1 (.edge 13 n7 n4032) (.color 3 n3933 n3933)))) (.edge 20 (.edge 5 n484 (.edge 19 (.edge 18 n129 n4041) (.color 1 n182 n185))) (.edge 1 (.edge 13 n7 (.edge 15 n4048 n3020)) (.color 5 n3951 n3951)))) (.edge 19 (.edge 3 (.edge 5 n295 (.color 17 n464 n464)) (.color 15 n669 n670)) (.witness 41)))))
private def n4062 : Certificate := (.color 19 (.witness 43) (.witness 84))
private def n4063 : Certificate := (.color 17 (.witness 20) n4062)
private def n4064 : Certificate := (.color 17 n4062 (.witness 107))
private def n4072 : Certificate := (.edge 9 (.edge 13 n1247 n166) (.color 3 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59))))
private def n4081 : Certificate := (.edge 4 (.edge 13 n7 n1565) (.color 8 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59))))
private def n4089 : Certificate := (.edge 4 n7 (.edge 6 (.edge 9 n1247 (.color 15 (.color 18 (.witness 68) n4062) (.color 18 n4062 (.witness 59)))) n4021))
private def n4091 : Certificate := (.color 6 n1334 n3206)
private def n4092 : Certificate := (.color 6 n3206 n1337)
private def n4096 : Certificate := (.color 9 n2834 n2834)
private def n4097 : Certificate := (.edge 4 n7 n4096)
private def n4098 : Certificate := (.color 11 n567 n2834)
private def n4099 : Certificate := (.color 11 n2834 n570)
private def n4116 : Certificate := (.edge 9 n1247 (.edge 8 (.edge 10 n76 (.color 11 (.color 15 n590 (.color 17 (.witness 21) (.witness 106))) (.color 15 (.color 17 (.witness 21) (.witness 106)) n591))) (.edge 15 (.edge 17 n83 n3921) (.color 4 (.witness 68) (.witness 59)))))
private def n4123 : Certificate := (.edge 8 (.edge 10 n76 (.edge 15 (.edge 17 n83 n3794) n1191)) (.color 11 (.color 15 n567 n3951) (.color 15 n3951 n570)))
private def n4128 : Certificate := (.color 8 (.color 15 n577 n3335) (.color 15 n3335 n578))
private def n4134 : Certificate := (.edge 6 (.edge 13 n1247 n3553) (.edge 15 (.edge 17 n83 n4021) n2807))
private def n4136 : Certificate := (.color 15 (.witness 68) (.witness 59))
private def n4144 : Certificate := (.edge 9 (.edge 13 n1247 n632) (.color 8 (.color 15 (.witness 68) n4062) (.color 15 n4062 (.witness 59))))
private def n4154 : Certificate := (.edge 1 (.edge 4 n7 (.color 11 n447 n448)) (.edge 15 (.edge 17 n83 n3777) n2071))
private def n4156 : Certificate := (.color 3 (.color 15 n577 n3335) (.color 15 n3335 n578))
private def n4161 : Certificate := (.edge 4 (.edge 13 n7 n1710) (.color 3 (.color 15 (.witness 68) n4062) (.color 15 n4062 (.witness 59))))
private def n4167 : Certificate := (.color 9 n3770 n3770)
private def n4169 : Certificate := (.color 11 n386 n3770)
private def n4170 : Certificate := (.color 11 n3770 n389)
private def n4178 : Certificate := (.edge 9 n1247 (.color 3 (.color 8 (.witness 68) n4062) (.color 8 n4062 (.witness 59))))
private def n4189 : Certificate := (.edge 18 (.edge 20 n129 (.edge 3 (.edge 4 n9 (.edge 5 n295 (.edge 8 (.edge 9 n105 (.color 10 n4063 n4064)) (.edge 15 (.edge 17 n83 n1557) (.edge 6 n4072 n1086))))) (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 15 (.edge 17 n83 n148) (.edge 1 n4081 n2351)))) (.edge 15 (.edge 17 n83 (.edge 13 (.edge 1 n4089 n3921) (.color 1 n4091 n4092))) (.edge 13 (.edge 1 (.edge 4 n7 n4096) (.color 6 n4098 n4099)) (.witness 27)))))) (.edge 5 (.edge 3 n295 (.edge 4 (.edge 20 n484 (.edge 13 (.edge 1 n7 (.edge 6 n4116 n4123)) (.color 8 (.color 15 n577 n3335) (.color 15 n3335 n578)))) (.edge 10 (.edge 8 n76 (.edge 9 (.edge 20 n35 n4134) (.color 11 n4136 n4136))) (.edge 15 (.edge 17 n83 (.edge 6 n4144 n782)) n1618)))) (.edge 10 (.edge 8 n76 (.edge 9 (.edge 20 n35 (.edge 13 (.edge 6 n1247 n4154) n4156)) (.edge 15 (.edge 17 n83 (.edge 1 n4161 n1872)) n244))) (.edge 15 (.edge 17 n83 (.edge 13 (.edge 1 (.edge 4 n7 n4167) (.color 6 n4169 n4170)) (.witness 52))) (.edge 13 (.edge 1 (.edge 4 n7 (.edge 6 n4178 n3993)) n3854) (.color 1 (.color 6 (.witness 56) (.color 11 n261 n260)) (.color 6 (.color 11 n261 n260) (.witness 71))))))))
private def n4191 : Certificate := (.edge 20 (.edge 5 n484 n2087) (.color 11 (.color 15 n567 n3951) (.color 15 n3951 n570)))
private def n4195 : Certificate := (.edge 10 n35 (.color 11 n3933 n3933))
private def n4200 : Certificate := (.color 4 (.witness 84) (.witness 43))
private def n4207 : Certificate := (.edge 10 n35 (.color 1 (.color 6 n182 n2931) (.color 6 n2931 n185)))
private def n4219 : Certificate := (.color 9 (.witness 84) (.witness 43))
private def n4224 : Certificate := (.edge 4 (.edge 13 (.edge 1 n7 (.edge 9 (.edge 6 n1247 (.edge 18 (.edge 3 n9 (.edge 8 n105 n4191)) (.edge 20 (.edge 5 n484 n4195) n2845))) (.color 3 n4200 n4200))) (.edge 18 (.edge 3 n9 (.edge 9 (.edge 8 n105 (.edge 20 (.edge 5 n484 n4207) (.color 11 n3552 n3552))) (.color 1 n4200 n4200))) (.color 4 (.color 9 (.witness 84) n3559) (.color 9 n3559 (.witness 43))))) (.edge 9 (.edge 6 (.edge 13 n1247 n4219) (.color 8 n4219 n4219)) (.witness 43)))
private def n4233 : Certificate := (.edge 15 (.edge 2 n5 (.edge 7 n485 (.color 15 (.witness 103) (.witness 24)))) (.witness 24))
private def n4237 : Certificate := (.color 2 (.witness 18) (.witness 109))
private def n4241 : Certificate := (.edge 16 n330 (.color 2 n1299 n1299))
private def n4242 : Certificate := (.color 6 n1299 n1299)
private def n4250 : Certificate := (.color 6 (.color 7 (.witness 20) (.witness 107)) (.color 7 (.witness 20) (.witness 107)))
private def n4254 : Certificate := (.edge 13 n1247 (.color 1 n1557 n1557))
private def n4263 : Certificate := (.color 3 (.witness 108) (.witness 19))
private def n4273 : Certificate := (.edge 10 (.edge 14 n1360 (.edge 17 n305 (.color 1 (.color 2 (.witness 18) n4263) (.color 2 n4263 (.witness 109))))) (.color 6 (.color 7 n38 (.color 9 n152 n153)) (.color 7 (.color 9 n152 n153) n37)))
private def n4277 : Certificate := (.color 10 n152 n153)
private def n4285 : Certificate := (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 1 n4 (.edge 8 (.edge 9 n105 (.edge 10 n76 (.edge 6 n1103 n4233))) (.edge 15 (.edge 16 n110 (.edge 17 n83 n4237)) (.edge 7 (.edge 9 n4241 n4242) (.witness 26))))))) (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 2 n5 (.edge 8 (.edge 9 n105 (.edge 10 n76 n4250)) (.edge 6 (.edge 9 n4254 n1557) (.witness 22)))))) (.edge 8 (.edge 9 n105 (.edge 10 n76 (.witness 28))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 16 n330 n4273) n1989)) (.color 6 (.color 7 n38 (.color 10 n152 n153)) (.color 7 (.color 10 n152 n153) n37))) n413))))
private def n4288 : Certificate := (.color 7 (.witness 17) (.witness 110))
private def n4291 : Certificate := (.edge 16 n8 n138)
private def n4292 : Certificate := (.color 1 n138 n138)
private def n4299 : Certificate := (.edge 13 n7 n148)
private def n4305 : Certificate := (.color 8 (.witness 108) (.witness 19))
private def n4311 : Certificate := (.color 4 (.witness 28) (.witness 99))
private def n4315 : Certificate := (.edge 5 (.edge 14 n11 (.edge 17 n12 (.color 6 (.color 7 (.witness 17) n4305) (.color 7 n4305 (.witness 110))))) (.color 1 (.color 2 n590 n4311) (.color 2 n4311 n591)))
private def n4319 : Certificate := (.color 5 (.witness 28) (.witness 99))
private def n4327 : Certificate := (.edge 10 n76 (.edge 12 (.edge 13 n106 (.edge 14 n77 (.edge 6 n1103 (.edge 15 (.edge 16 n110 (.edge 17 n83 n4288)) (.edge 2 (.edge 4 n4291 n4292) (.witness 25)))))) (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 7 n485 (.edge 1 (.edge 4 n4299 n148) (.witness 21))))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 n4315) n592)) (.color 1 (.color 2 n590 n4319) (.color 2 n4319 n591))) n2763))))
private def n4331 : Certificate := (.color 12 (.witness 99) (.witness 28))
private def n4341 : Certificate := (.edge 17 (.edge 5 n12 (.edge 10 n305 (.color 1 (.color 6 (.witness 24) n4331) (.color 6 n4331 (.witness 103))))) (.color 2 (.color 7 n577 (.color 16 (.witness 19) (.witness 108))) (.color 7 (.color 16 (.witness 19) (.witness 108)) n578)))
private def n4346 : Certificate := (.color 17 (.witness 19) (.witness 108))
private def n4349 : Certificate := (.color 2 (.color 7 n577 n4346) (.color 7 n4346 n578))
private def n4354 : Certificate := (.edge 13 n106 (.edge 14 n77 (.edge 15 (.edge 16 n110 (.edge 17 n83 (.witness 19))) (.edge 2 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 9 n330 n4341) (.color 1 n3082 n3082))) (.color 2 (.color 7 n577 n4346) (.color 7 n4346 n578))) n3020))))
private def n4355 : Certificate := (.color 15 (.witness 99) (.witness 28))
private def n4365 : Certificate := (.edge 14 (.edge 5 n11 (.edge 10 n1360 (.color 2 (.color 7 (.witness 20) n4355) (.color 7 n4355 (.witness 107))))) (.color 1 (.color 6 n1334 (.color 13 (.witness 19) (.witness 108))) (.color 6 (.color 13 (.witness 19) (.witness 108)) n1337)))
private def n4369 : Certificate := (.color 14 (.witness 19) (.witness 108))
private def n4382 : Certificate := (.edge 6 (.edge 14 n1360 n4349) (.edge 7 (.edge 17 n305 n4021) (.color 1 (.color 2 n567 n568) (.color 2 n568 n570))))
private def n4383 : Certificate := (.color 18 n261 n260)
private def n4392 : Certificate := (.edge 6 n1360 (.edge 7 (.edge 17 n305 (.edge 9 (.edge 16 n330 n4021) n421)) (.color 1 n567 n570)))
private def n4398 : Certificate := (.edge 7 (.edge 9 (.edge 16 n330 n4383) n592) (.color 1 (.color 6 n567 n2913) (.color 6 n2913 n570)))
private def n4404 : Certificate := (.color 6 n3020 n3020)
private def n4409 : Certificate := (.edge 10 n305 (.edge 9 (.edge 16 n330 (.edge 6 (.edge 13 n1247 n4404) n702)) n592))
private def n4412 : Certificate := (.color 1 (.color 6 n567 n2834) (.color 6 n2834 n570))
private def n4415 : Certificate := (.edge 13 n1247 (.color 2 (.color 7 n577 (.color 16 (.witness 19) (.witness 108))) (.color 7 (.color 16 (.witness 19) (.witness 108)) n578)))
private def n4417 : Certificate := (.edge 7 (.edge 16 n330 n4021) (.color 1 (.color 2 n567 n676) (.color 2 n676 n570)))
private def n4419 : Certificate := (.color 18 (.witness 76) (.witness 51))
private def n4424 : Certificate := (.edge 16 n330 (.edge 10 (.edge 14 n1360 n4349) (.color 6 (.color 7 n38 (.color 9 n152 n153)) (.color 7 (.color 9 n152 n153) n37))))
private def n4431 : Certificate := (.edge 10 n305 n2763)
private def n4437 : Certificate := (.edge 6 (.edge 10 (.edge 14 n1360 n4419) n2763) (.color 2 (.color 7 n567 n3383) (.color 7 n3383 n570)))
private def n4444 : Certificate := (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 10 (.edge 14 n1360 n3082) n2207)) (.edge 10 (.edge 14 n1360 n4419) n2763)) (.color 2 n567 n570))
private def n4452 : Certificate := (.edge 6 (.edge 14 n1360 (.edge 9 (.edge 13 n1247 n3082) n1996)) (.color 2 n567 n570))
private def n4455 : Certificate := (.edge 9 (.edge 13 n1247 n4383) n2763)
private def n4458 : Certificate := (.color 2 (.color 7 n567 n3951) (.color 7 n3951 n570))
private def n4466 : Certificate := (.edge 10 (.edge 14 n1360 n3020) (.color 6 (.color 7 n567 n1316) (.color 7 n1316 n570)))
private def n4477 : Certificate := (.edge 15 (.edge 16 n110 (.edge 17 n83 (.edge 1 (.edge 13 (.edge 4 n7 (.edge 6 (.edge 9 n1247 n4365) n4021)) (.color 1 (.color 6 n1334 n4369) (.color 6 n4369 n1337))) n3921))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 (.edge 5 (.edge 14 n11 n4349) (.edge 10 n4382 n4383))) (.edge 14 (.edge 5 n11 (.edge 10 n4392 n4398)) n3020))) (.edge 5 (.edge 14 n11 (.edge 17 (.edge 2 n12 (.edge 7 n4409 n4412)) (.edge 9 (.edge 6 n4415 n4417) n4419))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 n4424 n1989)) (.color 6 (.color 7 n38 n4277) (.color 7 n4277 n37))) n413))) (.edge 2 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.edge 17 n4431 n4437)) (.edge 5 (.edge 17 n12 n4444) n1989))) (.edge 17 (.edge 5 n12 (.edge 10 (.edge 7 n305 n4452) (.edge 6 n4455 n4458))) n3921)) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 16 n330 n4466) (.color 6 n567 n570))) (.color 6 (.color 7 n567 n1402) (.color 7 n1402 n570))) (.color 7 n567 n570)))))
private def n4483 : Certificate := (.color 20 (.witness 31) (.witness 96))
private def n4490 : Certificate := (.edge 20 (.edge 5 n484 (.edge 10 n35 (.color 14 (.color 17 (.witness 32) n4483) (.color 17 n4483 (.witness 95))))) n570)
private def n4494 : Certificate := (.color 13 (.witness 83) (.witness 44))
private def n4500 : Certificate := (.edge 5 n12 (.color 10 (.color 14 n182 n3951) (.color 14 n3951 n185)))
private def n4501 : Certificate := (.color 7 (.color 15 n567 n3951) (.color 15 n3951 n570))
private def n4508 : Certificate := (.color 4 (.witness 92) (.witness 35))
private def n4512 : Certificate := (.edge 14 n1360 (.color 5 n1402 n1402))
private def n4513 : Certificate := (.color 7 n2658 n2659)
private def n4520 : Certificate := (.edge 15 n485 (.color 2 n1185 n1185))
private def n4521 : Certificate := (.color 6 n1185 n1185)
private def n4529 : Certificate := (.edge 14 n1360 (.edge 8 (.edge 15 n485 (.color 2 n4508 n4508)) n3921))
private def n4535 : Certificate := (.edge 5 (.edge 17 n12 n3921) (.color 6 n4494 n4494))
private def n4536 : Certificate := (.color 7 n1570 n1570)
private def n4542 : Certificate := (.edge 14 n1360 n4200)
private def n4544 : Certificate := (.color 18 (.witness 15) (.witness 112))
private def n4545 : Certificate := (.color 15 n567 n4544)
private def n4546 : Certificate := (.color 15 n4544 n570)
private def n4554 : Certificate := (.edge 12 n106 (.edge 9 (.edge 6 n1247 (.edge 8 n105 (.edge 16 (.edge 2 n8 (.edge 7 n330 (.edge 15 n110 n4490))) (.edge 20 (.edge 5 n484 (.edge 10 n35 n4494)) (.edge 17 (.edge 2 n4500 n4501) n1337))))) (.edge 16 (.edge 2 n8 (.edge 15 n110 (.edge 20 (.edge 14 n36 (.edge 17 n44 n4508)) (.edge 10 (.edge 6 n4512 n4513) n591)))) (.edge 20 (.edge 5 n484 (.edge 14 n36 (.edge 7 (.edge 8 n4520 n4521) (.witness 42)))) (.edge 7 (.edge 10 (.edge 17 n305 (.edge 6 n4529 n3880)) (.edge 8 (.edge 15 n485 n2763) (.edge 2 n4535 n4536))) (.edge 2 (.edge 5 (.edge 17 n12 n3919) (.color 6 n2758 n2759)) (.edge 6 (.edge 10 n4542 n1570) (.color 8 n4545 n4546))))))))
private def n4556 : Certificate := (.color 16 (.witness 83) (.witness 44))
private def n4559 : Certificate := (.color 6 (.color 12 n567 n2913) (.color 12 n2913 n570))
private def n4566 : Certificate := (.edge 12 n1103 (.color 1 n1585 n1585))
private def n4574 : Certificate := (.edge 17 n305 (.edge 8 (.edge 12 n1103 (.color 1 n4508 n4508)) n4404))
private def n4575 : Certificate := (.color 6 n3025 n3025)
private def n4580 : Certificate := (.edge 5 (.edge 14 n11 n1565) (.color 7 n4556 n4556))
private def n4585 : Certificate := (.edge 17 n305 n2927)
private def n4587 : Certificate := (.color 12 n567 n4544)
private def n4588 : Certificate := (.color 12 n4544 n570)
private def n4596 : Certificate := (.edge 2 n8 (.edge 15 n110 (.edge 9 (.edge 7 n330 (.edge 8 n105 (.edge 20 (.edge 5 n484 (.edge 10 n35 n4556)) (.edge 14 (.edge 1 n3480 n4559) n578)))) (.edge 20 (.edge 5 n484 (.edge 17 n44 (.edge 6 (.edge 8 n4566 n1585) (.witness 38)))) (.edge 6 (.edge 10 (.edge 14 n1360 (.edge 7 n4574 n4575)) (.edge 8 (.edge 12 n1103 n592) (.edge 1 n4580 n2455))) (.edge 1 (.edge 5 n3431 (.color 7 n584 n585)) (.edge 7 (.edge 10 n4585 n1239) (.color 8 n4587 n4588))))))))
private def n4600 : Certificate := (.edge 1 n11 (.edge 2 (.edge 17 n12 (.color 6 (.color 7 (.witness 21) (.witness 106)) (.color 7 (.witness 21) (.witness 106)))) n4536))
private def n4605 : Certificate := (.edge 15 n485 (.edge 17 (.edge 2 n12 (.edge 10 n305 n592)) n4305))
private def n4608 : Certificate := (.edge 2 (.edge 17 n12 (.color 6 n4305 n4305)) (.color 1 n4200 n4200))
private def n4613 : Certificate := (.edge 2 n12 (.edge 10 n305 (.color 1 n1034 n1035)))
private def n4616 : Certificate := (.edge 1 (.edge 14 n11 (.color 7 n4305 n4305)) (.color 2 n2927 n2927))
private def n4627 : Certificate := (.edge 2 n12 (.edge 7 n305 (.color 12 n4545 n4546)))
private def n4630 : Certificate := (.color 5 (.witness 44) (.witness 83))
private def n4646 : Certificate := (.edge 14 n1360 (.edge 17 n305 (.color 1 (.color 2 (.witness 34) n4508) (.color 2 n4508 (.witness 93)))))
private def n4647 : Certificate := (.color 8 (.witness 44) (.witness 83))
private def n4650 : Certificate := (.color 6 (.color 7 n79 n4647) (.color 7 n4647 n78))
private def n4657 : Certificate := (.color 10 (.witness 44) (.witness 83))
private def n4661 : Certificate := (.color 7 (.color 9 n79 n4657) (.color 9 n4657 n78))
private def n4665 : Certificate := (.edge 5 (.edge 20 n484 (.edge 8 (.edge 9 n105 (.edge 6 (.edge 12 (.triangle 16) (.edge 14 (.edge 10 n1360 n4600) (.edge 7 n4605 n4608))) (.edge 7 (.edge 15 n485 (.edge 17 n4613 n4616)) (.edge 1 (.edge 14 n11 n646) (.color 2 n2360 n2361))))) (.edge 14 (.edge 1 n11 (.edge 10 (.edge 6 n1360 (.edge 17 n4627 n2858)) (.color 2 (.color 4 n456 n4630) (.color 4 n4630 n459)))) (.color 5 (.color 10 (.witness 44) n4346) (.color 10 n4346 (.witness 83)))))) (.edge 8 (.edge 9 n105 (.edge 6 (.edge 12 (.triangle 16) (.edge 7 (.edge 15 n485 (.edge 10 n4646 n4650)) n2550)) n554)) (.edge 10 (.edge 6 (.edge 14 n1360 n4657) (.color 7 (.color 9 (.witness 81) n4657) (.color 9 n4657 (.witness 46)))) (.witness 44))))
private def n4669 : Certificate := (.color 9 (.witness 92) (.witness 35))
private def n4672 : Certificate := (.edge 14 n11 n676)
private def n4673 : Certificate := (.color 2 (.color 3 n567 n676) (.color 3 n676 n570))
private def n4679 : Certificate := (.edge 15 n5 n183)
private def n4680 : Certificate := (.color 1 n183 n183)
private def n4688 : Certificate := (.edge 14 n11 (.edge 3 (.edge 15 n5 (.color 7 n4669 n4669)) n4021))
private def n4693 : Certificate := (.edge 10 (.edge 17 n305 n4021) (.color 1 n4494 n4494))
private def n4697 : Certificate := (.color 7 (.color 9 n440 (.color 10 n178 n175)) (.color 9 (.color 10 n178 n175) n441))
private def n4701 : Certificate := (.edge 17 n305 n3777)
private def n4710 : Certificate := (.edge 6 n1247 (.edge 12 n106 (.edge 16 (.edge 7 n330 (.edge 15 (.triangle 31) (.edge 20 (.edge 14 n36 (.edge 17 n44 n4669)) (.edge 5 (.edge 1 n4672 n4673) n37)))) (.edge 20 (.edge 10 n35 (.edge 14 n36 (.edge 2 (.edge 3 n4679 n4680) (.witness 41)))) (.edge 2 (.edge 5 (.edge 17 n12 (.edge 1 n4688 n3786)) (.edge 3 (.edge 15 n5 n413) (.edge 7 n4693 n2120))) (.edge 1 (.edge 5 (.edge 14 n11 n4697) (.color 7 n447 n448)) (.edge 7 (.edge 10 n4701 n1352) (.color 3 n4545 n4546))))))))
private def n4711 : Certificate := (.edge 12 n4 n193)
private def n4719 : Certificate := (.edge 17 n12 (.edge 3 (.edge 12 n4 (.color 6 n4669 n4669)) (.color 1 n3082 n3082)))
private def n4724 : Certificate := (.edge 10 (.edge 14 n1360 n166) (.color 2 n4556 n4556))
private def n4725 : Certificate := (.color 1 n1091 n1091)
private def n4732 : Certificate := (.edge 14 n1360 n3089)
private def n4742 : Certificate := (.edge 12 n4 (.edge 2 (.edge 15 n5 n413) (.color 7 n447 n448)))
private def n4749 : Certificate := (.edge 2 (.edge 5 n12 (.edge 3 (.edge 15 n5 n1091) n857)) (.color 9 n429 n432))
private def n4752 : Certificate := (.edge 3 (.edge 15 n5 (.color 7 n2944 n2944)) n2858)
private def n4753 : Certificate := (.color 7 (.color 9 n429 n1382) (.color 9 n1382 n432))
private def n4760 : Certificate := (.edge 3 (.edge 15 n5 n166) (.color 6 (.color 9 n79 n4657) (.color 9 n4657 n78)))
private def n4764 : Certificate := (.edge 3 (.edge 12 n4 (.color 6 n4219 n4219)) n3552)
private def n4765 : Certificate := (.color 6 (.color 9 n429 n1382) (.color 9 n1382 n432))
private def n4769 : Certificate := (.edge 12 n4 n4263)
private def n4770 : Certificate := (.color 2 n4263 n4263)
private def n4780 : Certificate := (.edge 14 n11 (.edge 17 n12 (.color 6 (.color 7 (.witness 33) n4669) (.color 7 n4669 (.witness 94)))))
private def n4781 : Certificate := (.color 3 (.witness 44) (.witness 83))
private def n4784 : Certificate := (.color 1 (.color 2 n456 n4781) (.color 2 n4781 n459))
private def n4795 : Certificate := (.edge 16 (.edge 7 n330 (.edge 15 n110 (.edge 20 (.edge 10 n35 (.edge 17 n44 (.edge 1 (.edge 3 n4711 n193) (.witness 37)))) (.edge 1 (.edge 5 (.edge 14 n11 (.edge 2 n4719 n3332)) (.edge 3 (.edge 12 n4 n1989) (.edge 6 n4724 n4725))) (.edge 2 (.edge 5 (.edge 17 n12 n3071) (.color 6 n2015 n2016)) (.edge 6 (.edge 10 n4732 n1605) (.color 3 n4587 n4588))))))) (.edge 10 (.edge 20 n35 (.edge 14 (.edge 6 n1360 (.edge 1 (.edge 5 n11 (.edge 3 n4742 n4661)) (.edge 17 (.edge 7 n305 n4749) (.edge 2 n4752 n4753)))) (.edge 17 (.edge 7 n305 (.edge 2 (.edge 5 n12 n4760) (.edge 1 n4764 n4765))) (.edge 3 (.edge 1 n4769 n4770) (.witness 19))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 5 n4780 n4784)) n662)) (.color 1 (.color 2 n456 n4630) (.color 2 n4630 n459))) n2196)))
private def n4812 : Certificate := (.edge 6 n1360 (.edge 17 (.edge 2 n12 (.color 7 n429 n432)) (.color 2 (.color 7 n429 n3534) (.color 7 n3534 n432))))
private def n4819 : Certificate := (.edge 7 (.edge 10 n305 n662) (.color 1 (.color 6 n429 n2841) (.color 6 n2841 n432)))
private def n4821 : Certificate := (.color 15 n212 n4419)
private def n4822 : Certificate := (.color 15 n4419 n211)
private def n4837 : Certificate := (.edge 8 n1103 (.edge 7 (.edge 10 n305 (.edge 16 (.edge 20 n44 n1565) n662)) (.color 16 n2961 n2962)))
private def n4842 : Certificate := (.edge 7 (.edge 10 n305 (.color 16 n697 n698)) (.edge 16 (.edge 20 n44 n3025) (.color 1 n429 n432)))
private def n4845 : Certificate := (.color 12 (.witness 35) (.witness 92))
private def n4854 : Certificate := (.edge 17 (.edge 7 n305 (.edge 16 (.edge 20 n44 n166) n2550)) (.color 1 (.color 6 n1218 n4845) (.color 6 n4845 n1221)))
private def n4860 : Certificate := (.edge 16 (.edge 20 n44 (.color 1 n4331 n4331)) n554)
private def n4872 : Certificate := (.edge 2 (.edge 5 n12 n2036) (.edge 16 (.edge 20 n44 n3089) (.color 6 n429 n432)))
private def n4877 : Certificate := (.edge 20 n44 (.color 6 n4331 n4331))
private def n4878 : Certificate := (.edge 16 n4877 n2196)
private def n4885 : Certificate := (.color 14 n3161 n3161)
private def n4887 : Certificate := (.color 16 n429 n3161)
private def n4888 : Certificate := (.color 16 n3161 n432)
private def n4897 : Certificate := (.edge 15 (.edge 16 n110 (.edge 3 (.edge 1 n4 (.edge 2 n5 (.edge 8 (.edge 6 n1103 (.color 7 n429 n432)) (.color 6 (.color 7 n429 n1382) (.color 7 n1382 n432))))) (.edge 8 (.edge 6 n1103 (.edge 7 n485 (.color 1 (.color 2 n429 n646) (.color 2 n646 n432)))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 10 n4812 n2196)) (.edge 17 (.edge 2 n12 n4819) (.color 12 n4821 n4822))) (.color 6 (.color 7 n79 n4657) (.color 7 n4657 n78)))))) (.edge 1 (.edge 3 n4 (.edge 5 (.edge 14 n11 (.edge 17 (.edge 2 n12 (.edge 6 n4837 n4842)) (.color 1 (.color 6 n1218 n4845) (.color 6 n4845 n1221)))) (.edge 6 (.edge 8 n1103 (.edge 10 (.edge 14 n1360 n4854) n4556)) (.edge 17 (.edge 7 (.edge 10 n305 n4860) (.color 2 n224 n224)) n3443)))) (.edge 6 (.edge 8 n1103 (.edge 10 (.edge 14 n1360 (.edge 17 (.edge 7 n305 n4872) n3396)) (.edge 17 (.edge 2 (.edge 5 n12 n4878) (.color 7 n1605 n1605)) n3396))) (.edge 17 (.edge 2 (.edge 5 n12 (.edge 7 (.edge 10 n305 n4885) (.color 2 n4887 n4888))) (.color 7 n4887 n4888)) n1221))))
private def n4906 : Certificate := (.edge 10 n1360 (.edge 7 (.edge 8 n485 (.edge 13 (.edge 20 n36 n3921) n2196)) (.color 13 (.color 18 n267 n2770) (.color 18 n2770 n270))))
private def n4911 : Certificate := (.edge 7 (.edge 8 n485 (.color 13 n3701 n3702)) (.edge 13 (.edge 20 n36 n3794) (.color 2 n429 n432)))
private def n4914 : Certificate := (.color 15 n212 n211)
private def n4923 : Certificate := (.edge 14 (.edge 6 n1360 (.edge 13 (.edge 20 n36 n4021) n554)) (.color 2 (.color 7 n440 n4914) (.color 7 n4914 n441)))
private def n4929 : Certificate := (.edge 13 (.edge 20 n36 (.color 2 n4355 n4355)) n2550)
private def n4939 : Certificate := (.edge 1 (.edge 5 n11 (.color 13 (.color 18 n233 n468) (.color 18 n468 n232))) (.edge 13 (.edge 20 n36 n3777) (.color 7 n429 n432)))
private def n4941 : Certificate := (.color 6 n3971 n3971)
private def n4946 : Certificate := (.edge 13 (.edge 20 n36 (.color 7 n4355 n4355)) n662)
private def n4961 : Certificate := (.edge 16 n110 (.edge 2 (.edge 3 n5 (.edge 5 (.edge 17 n12 (.edge 14 (.edge 1 n11 (.edge 6 n4906 n4911)) (.color 2 (.color 7 n440 n4914) (.color 7 n4914 n441)))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 n4923) n4494)) (.edge 14 (.edge 6 (.edge 10 n1360 n4929) (.color 1 n220 n220)) n524)))) (.edge 7 (.edge 8 n485 (.edge 10 (.edge 17 n305 (.edge 14 (.edge 6 n1360 n4939) n4941)) (.edge 14 (.edge 1 (.edge 5 n11 n4946) n1602) n1794))) (.edge 14 (.edge 1 (.edge 5 n11 (.edge 6 (.edge 10 n1360 n3612) (.color 1 n3764 n3765))) (.color 6 n3764 n3765)) n441))))
private def n4967 : Certificate := (.edge 20 (.edge 13 n36 (.color 16 n429 n432)) (.color 3 (.color 8 n567 n4544) (.color 8 n4544 n570)))
private def n4971 : Certificate := (.edge 16 n44 (.color 6 (.color 7 n429 n1198) (.color 7 n1198 n432)))
private def n4983 : Certificate := (.edge 16 n44 (.color 1 (.color 2 n429 n430) (.color 2 n430 n432)))
private def n4987 : Certificate := (.color 1 (.color 13 n1218 (.color 14 n212 n211)) (.color 13 (.color 14 n212 n211) n1221))
private def n4996 : Certificate := (.color 17 (.witness 35) (.witness 92))
private def n5004 : Certificate := (.edge 14 (.edge 5 (.edge 1 n11 (.edge 17 (.edge 2 n12 (.edge 10 (.edge 6 n1360 (.edge 7 n305 n4967)) (.edge 20 (.edge 13 n36 n4971) n1598))) (.color 6 (.color 13 n1218 (.color 14 n212 n211)) (.color 13 (.color 14 n212 n211) n1221)))) (.edge 10 (.edge 6 n1360 (.edge 17 (.edge 7 n305 (.edge 20 (.edge 13 n36 n4983) n216)) n4987)) (.color 14 (.color 17 n212 (.color 20 n152 n153)) (.color 17 (.color 20 n152 n153) n211)))) (.edge 17 (.edge 2 (.edge 5 n12 (.color 10 n4996 n4996)) (.color 7 (.color 16 n440 n4996) (.color 16 n4996 n441))) n212))
private def n5017 : Certificate := (.edge 20 (.edge 4 n484 (.edge 9 n35 (.color 13 (.color 16 (.witness 64) n4483) (.color 16 n4483 (.witness 63))))) n570)
private def n5021 : Certificate := (.color 13 (.witness 72) (.witness 55))
private def n5027 : Certificate := (.edge 4 n8 (.color 9 (.color 13 (.witness 72) n3383) (.color 13 n3383 (.witness 55))))
private def n5028 : Certificate := (.color 7 (.color 15 n567 n3383) (.color 15 n3383 n570))
private def n5035 : Certificate := (.color 4 n903 n905)
private def n5039 : Certificate := (.edge 13 n1247 (.color 4 n1316 n1316))
private def n5040 : Certificate := (.color 7 (.color 8 n567 n1316) (.color 8 n1316 n570))
private def n5047 : Certificate := (.edge 15 n485 (.color 2 n1213 n1213))
private def n5048 : Certificate := (.color 6 n1213 n1213)
private def n5053 : Certificate := (.color 5 (.witness 60) (.witness 67))
private def n5059 : Certificate := (.edge 13 n1247 (.edge 8 (.edge 15 n485 (.color 2 (.color 4 n903 n5053) (.color 4 n5053 n905))) n3921))
private def n5063 : Certificate := (.color 14 (.witness 51) (.witness 76))
private def n5064 : Certificate := (.color 13 (.witness 72) n5063)
private def n5065 : Certificate := (.color 13 n5063 (.witness 55))
private def n5067 : Certificate := (.edge 4 (.edge 16 n8 n3921) (.color 6 n5064 n5065))
private def n5074 : Certificate := (.edge 13 n1247 (.color 4 n267 n270))
private def n5076 : Certificate := (.color 19 (.witness 15) (.witness 112))
private def n5077 : Certificate := (.color 15 n567 n5076)
private def n5078 : Certificate := (.color 15 n5076 n570)
private def n5086 : Certificate := (.edge 12 n77 (.edge 10 (.edge 6 n1360 (.edge 8 n76 (.edge 17 (.edge 2 n12 (.edge 7 n305 (.edge 15 n83 n5017))) (.edge 20 (.edge 4 n484 (.edge 9 n35 n5021)) (.edge 16 (.edge 2 n5027 n5028) n1337))))) (.edge 17 (.edge 2 n12 (.edge 15 n83 (.edge 20 (.edge 13 n36 (.edge 16 n44 n5035)) (.edge 9 (.edge 6 n5039 n5040) n591)))) (.edge 20 (.edge 4 n484 (.edge 13 n36 (.edge 7 (.edge 8 n5047 n5048) (.witness 53)))) (.edge 7 (.edge 9 (.edge 16 n330 (.edge 6 n5059 n3880)) (.edge 8 (.edge 15 n485 n2763) (.edge 2 n5067 n4536))) (.edge 2 (.edge 4 (.edge 16 n8 n3686) (.color 6 n2161 n2161)) (.edge 6 (.edge 9 n5074 n1570) (.color 8 n5077 n5078))))))))
private def n5088 : Certificate := (.color 15 (.color 16 n429 n432) (.color 16 n429 n432))
private def n5094 : Certificate := (.edge 3 n5 (.color 8 (.color 12 (.witness 72) n3534) (.color 12 n3534 (.witness 55))))
private def n5095 : Certificate := (.color 7 n3534 n3534)
private def n5102 : Certificate := (.edge 12 n1103 (.color 3 n1198 n1198))
private def n5103 : Certificate := (.color 7 n1198 n1198)
private def n5113 : Certificate := (.edge 12 n1103 (.edge 9 (.edge 16 n330 (.color 2 (.color 3 n903 n5053) (.color 3 n5053 n905))) n3396))
private def n5116 : Certificate := (.color 7 (.color 8 (.witness 37) n2944) (.color 8 n2944 (.witness 90)))
private def n5124 : Certificate := (.edge 3 (.edge 15 n5 n3396) (.color 6 (.color 12 (.witness 72) n5063) (.color 12 n5063 (.witness 55))))
private def n5127 : Certificate := (.color 7 (.color 15 (.witness 37) n1605) (.color 15 n1605 (.witness 90)))
private def n5132 : Certificate := (.edge 12 n1103 n1826)
private def n5134 : Certificate := (.color 20 (.witness 15) (.witness 112))
private def n5135 : Certificate := (.color 16 n429 n5134)
private def n5136 : Certificate := (.color 16 n5134 n432)
private def n5144 : Certificate := (.edge 4 n484 (.edge 13 (.triangle 30) (.edge 10 (.edge 6 (.triangle 18) (.edge 9 n35 (.edge 17 (.edge 2 n12 (.edge 7 n305 n5088)) (.edge 15 (.edge 2 n5094 n5095) (.witness 39))))) (.edge 17 (.edge 2 n12 (.edge 16 n44 (.edge 8 (.edge 6 n5102 n5103) (.witness 45)))) (.edge 7 (.edge 8 (.edge 15 (.triangle 19) (.edge 6 n5113 n5116)) (.edge 9 (.edge 16 n330 n2196) (.edge 2 n5124 n5127))) (.edge 2 (.edge 3 (.edge 15 n5 n3406) (.color 6 n2292 n2292)) (.edge 6 (.edge 8 n5132 n1921) (.color 9 n5135 n5136))))))))
private def n5145 : Certificate := (.edge 3 n5 (.edge 4 (.edge 16 n8 n3686) (.color 6 n2161 n2161)))
private def n5150 : Certificate := (.edge 13 n1247 (.edge 16 (.edge 4 n8 (.edge 7 n330 n3408)) n2799))
private def n5155 : Certificate := (.edge 4 (.edge 16 n8 n2799) (.color 2 (.color 3 n590 n4319) (.color 3 n4319 n591)))
private def n5161 : Certificate := (.edge 4 n8 (.edge 7 n330 (.color 2 n1921 n1921)))
private def n5163 : Certificate := (.edge 3 (.edge 15 n5 n2799) (.color 2 (.color 4 n456 n4630) (.color 4 n4630 n459)))
private def n5173 : Certificate := (.edge 4 n8 (.edge 9 n330 (.color 12 n5064 n5065)))
private def n5176 : Certificate := (.color 2 (.witness 112) (.witness 15))
private def n5188 : Certificate := (.edge 13 n1247 (.edge 16 n330 (.color 3 (.color 4 n903 n5053) (.color 4 n5053 n905))))
private def n5191 : Certificate := (.color 6 (.witness 112) (.witness 15))
private def n5199 : Certificate := (.color 7 (.witness 112) (.witness 15))
private def n5204 : Certificate := (.edge 2 (.edge 17 n12 (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 12 (.triangle 16) (.edge 15 (.edge 7 n485 n5145) (.edge 9 n5150 n5155))) (.edge 9 (.edge 13 (.triangle 17) (.edge 16 n5161 n5163)) (.edge 3 (.edge 15 n5 n1953) n1953)))) (.edge 15 (.edge 3 n5 (.edge 7 (.edge 8 n485 (.edge 16 n5173 n2858)) n5176)) (.color 2 (.color 7 (.witness 112) (.color 16 (.witness 7) (.witness 120))) (.color 7 (.color 16 (.witness 7) (.witness 120)) (.witness 15)))))) (.edge 6 (.edge 10 n1360 (.edge 8 (.edge 12 (.triangle 16) (.edge 7 (.edge 15 n485 (.edge 9 n5188 n1598)) n5191)) (.color 6 (.color 7 (.witness 112) n1818) (.color 7 n1818 (.witness 15))))) (.edge 7 (.edge 8 (.edge 15 n485 n5199) n5199) (.witness 15))))
private def n5208 : Certificate := (.color 16 (.witness 68) (.witness 59))
private def n5211 : Certificate := (.color 6 (.color 12 n567 n2834) (.color 12 n2834 n570))
private def n5218 : Certificate := (.edge 12 n1103 (.color 1 n1618 n1618))
private def n5226 : Certificate := (.edge 16 n330 (.edge 8 (.edge 12 n1103 (.color 1 (.color 4 n903 n5053) (.color 4 n5053 n905))) n4404))
private def n5229 : Certificate := (.color 17 (.witness 51) (.witness 76))
private def n5233 : Certificate := (.edge 4 (.edge 13 n7 n1565) (.color 7 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59))))
private def n5237 : Certificate := (.color 7 (.color 8 n577 n1302) (.color 8 n1302 n578))
private def n5240 : Certificate := (.edge 16 n330 n1191)
private def n5242 : Certificate := (.color 12 n567 n5076)
private def n5243 : Certificate := (.color 12 n5076 n570)
private def n5251 : Certificate := (.edge 3 n295 (.edge 15 n83 (.edge 10 (.edge 7 n305 (.edge 8 n76 (.edge 20 (.edge 4 n484 (.edge 9 n35 n5208)) (.edge 13 (.edge 1 n4097 n5211) n578)))) (.edge 20 (.edge 4 n484 (.edge 16 n44 (.edge 6 (.edge 8 n5218 n1618) n639))) (.edge 6 (.edge 9 (.edge 13 n1247 (.edge 7 n5226 n4575)) (.edge 8 (.edge 12 n1103 n592) (.edge 1 n5233 n2455))) (.edge 1 (.edge 4 (.edge 13 n7 n5237) (.color 7 n687 n687)) (.edge 7 (.edge 9 n5240 n1239) (.color 8 n5242 n5243))))))))
private def n5253 : Certificate := (.edge 3 n4 (.color 8 n2841 n2841))
private def n5254 : Certificate := (.color 6 n2841 n2841)
private def n5262 : Certificate := (.edge 15 n485 (.edge 9 (.edge 13 n1247 (.color 1 (.color 3 n903 n5053) (.color 3 n5053 n905))) n4941))
private def n5265 : Certificate := (.color 6 (.color 8 n178 n4219) (.color 8 n4219 n175))
private def n5273 : Certificate := (.edge 3 (.edge 12 n4 n1794) (.color 7 (.color 15 (.witness 68) n5229) (.color 15 n5229 (.witness 59))))
private def n5277 : Certificate := (.color 7 n842 n842)
private def n5280 : Certificate := (.edge 15 n485 n1309)
private def n5282 : Certificate := (.color 13 n429 n5134)
private def n5283 : Certificate := (.color 13 n5134 n432)
private def n5291 : Certificate := (.edge 13 n1247 n3310)
private def n5296 : Certificate := (.edge 1 (.edge 4 (.edge 13 n7 (.color 6 n3310 n3310)) (.color 1 (.color 3 n590 n4319) (.color 3 n4319 n591))) n1598)
private def n5303 : Certificate := (.edge 1 (.edge 3 (.edge 12 n4 (.edge 4 (.edge 13 n7 n3310) (.color 1 n1309 n1309))) n2992) n2852)
private def n5307 : Certificate := (.edge 3 (.edge 12 n4 (.edge 4 (.edge 13 n7 n3310) (.color 1 (.color 3 n590 n4319) (.color 3 n4319 n591)))) (.color 1 (.color 12 n590 n1019) (.color 12 n1019 n591)))
private def n5313 : Certificate := (.edge 1 (.edge 4 n7 (.color 1 n821 n821)) n5199)
private def n5317 : Certificate := (.edge 3 (.edge 12 n4 (.color 6 n3310 n3310)) (.color 1 (.color 4 n456 n4630) (.color 4 n4630 n459)))
private def n5318 : Certificate := (.color 3 n2357 n2357)
private def n5330 : Certificate := (.edge 4 n7 (.edge 9 n1247 (.color 15 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59)))))
private def n5334 : Certificate := (.color 1 (.color 6 n1735 (.color 12 (.witness 11) (.witness 116))) (.color 6 (.color 12 (.witness 11) (.witness 116)) n1738))
private def n5337 : Certificate := (.color 1 (.witness 112) (.witness 15))
private def n5347 : Certificate := (.edge 20 (.edge 4 n484 (.edge 16 n44 (.edge 10 (.edge 7 n305 (.edge 9 n35 (.edge 12 (.edge 1 n5253 n5254) (.witness 43)))) (.edge 6 (.edge 8 (.edge 12 n1103 (.edge 7 n5262 n5265)) (.edge 9 (.edge 13 n1247 n662) (.edge 1 n5273 n2319))) (.edge 1 (.edge 3 (.edge 12 n4 n5277) (.color 7 n657 n657)) (.edge 7 (.edge 8 n5280 n821) (.color 9 n5282 n5283))))))) (.edge 7 (.edge 10 n305 (.edge 8 (.edge 15 n485 (.edge 6 (.edge 12 n1103 (.edge 9 n5291 n5296)) (.edge 9 (.edge 16 n330 n5303) (.edge 1 n5307 n5199)))) (.edge 9 (.edge 16 n330 (.edge 13 (.edge 6 n1247 n5313) (.edge 1 n5317 n5318))) (.edge 1 (.edge 3 (.edge 12 n4 n366) n366) n365)))) (.edge 1 (.edge 12 (.edge 3 n4 (.edge 6 (.edge 8 n1103 (.edge 13 n5330 n5334)) n5337)) (.color 1 (.color 6 n1735 (.color 13 (.witness 11) (.witness 116))) (.color 6 (.color 13 (.witness 11) (.witness 116)) n1738))) n5191)))
private def n5353 : Certificate := (.color 7 (.witness 116) (.color 16 (.witness 3) (.witness 124)))
private def n5354 : Certificate := (.color 7 (.color 16 (.witness 3) (.witness 124)) (.witness 11))
private def n5363 : Certificate := (.edge 15 n485 (.edge 9 n5291 (.color 3 n4508 n4508)))
private def n5367 : Certificate := (.edge 7 (.edge 16 n330 n4263) n5191)
private def n5380 : Certificate := (.edge 15 n5 (.edge 7 (.edge 16 n330 (.edge 10 (.edge 20 n35 n4770) n2196)) n3071))
private def n5385 : Certificate := (.edge 7 (.edge 16 n330 (.color 5 n1382 n1382)) (.edge 10 (.edge 20 n35 n5191) n1921))
private def n5388 : Certificate := (.color 3 (.witness 76) (.witness 51))
private def n5395 : Certificate := (.edge 9 (.edge 16 n330 (.edge 10 (.edge 20 n35 n5199) n821)) n5388)
private def n5397 : Certificate := (.color 10 n386 n5134)
private def n5398 : Certificate := (.color 10 n5134 n389)
private def n5403 : Certificate := (.edge 20 n35 n5176)
private def n5404 : Certificate := (.color 2 n387 n387)
private def n5415 : Certificate := (.edge 6 (.edge 13 n1247 (.edge 10 (.edge 20 n35 (.color 1 n4263 n4263)) n662)) n4697)
private def n5422 : Certificate := (.color 9 (.color 16 n440 n3559) (.color 16 n3559 n441))
private def n5424 : Certificate := (.edge 20 n35 n5337)
private def n5425 : Certificate := (.color 1 n387 n387)
private def n5439 : Certificate := (.edge 4 (.edge 20 n484 (.edge 1 (.edge 12 n4 (.edge 13 n7 (.edge 2 (.edge 15 n5 (.color 2 n5353 n5354)) n3310))) (.edge 2 (.edge 15 n5 (.edge 16 n8 n2799)) (.edge 6 (.edge 8 (.edge 12 n1103 (.edge 7 n5363 n5191)) (.edge 9 (.edge 13 n1247 n5367) (.color 3 n2465 n2466))) n5199)))) (.edge 12 (.edge 1 n4 (.edge 6 (.edge 8 n1103 (.edge 9 (.edge 13 n1247 (.edge 2 n5380 n5385)) (.color 2 n5388 n5388))) (.edge 15 (.edge 2 n5 (.edge 7 (.edge 8 n485 n5395) (.color 5 n5397 n5398))) (.edge 9 (.edge 7 (.edge 16 n330 n3814) (.edge 10 n5403 n5404)) n4845)))) (.edge 15 (.edge 2 n5 (.edge 7 (.edge 8 n485 (.edge 9 (.edge 16 n330 n5415) (.color 1 n5388 n5388))) (.edge 9 (.edge 6 (.edge 13 n1247 n5422) (.edge 10 n5424 n5425)) (.color 15 n212 n211)))) (.edge 9 (.edge 6 (.edge 13 n1247 n4669) (.edge 7 (.edge 16 n330 n4669) (.color 8 n4669 n4669))) n212))))
private def n5445 : Certificate := (.edge 16 n8 (.edge 7 (.edge 15 n485 (.edge 10 (.edge 19 n76 (.color 2 n4508 n4508)) n2763)) n3919))
private def n5449 : Certificate := (.edge 7 (.edge 15 n485 (.color 5 n1402 n1402)) (.edge 10 (.edge 19 n76 n5191) n1570))
private def n5452 : Certificate := (.color 4 (.witness 76) (.witness 51))
private def n5459 : Certificate := (.edge 8 (.edge 15 n485 (.edge 10 (.edge 19 n76 n5199) n1239)) n5452)
private def n5461 : Certificate := (.color 10 n386 n5076)
private def n5462 : Certificate := (.color 10 n5076 n389)
private def n5467 : Certificate := (.edge 19 n76 n5176)
private def n5468 : Certificate := (.color 2 n534 n534)
private def n5478 : Certificate := (.edge 6 (.edge 12 n1103 (.edge 10 (.edge 19 n76 (.color 1 n4508 n4508)) n592)) n3023)
private def n5484 : Certificate := (.edge 19 n76 n5337)
private def n5485 : Certificate := (.color 1 n534 n534)
private def n5498 : Certificate := (.edge 20 n484 (.edge 13 (.edge 1 n7 (.edge 6 (.edge 9 n1247 (.edge 8 (.edge 12 n1103 (.edge 2 n5445 n5449)) (.color 2 n5452 n5452))) (.edge 16 (.edge 2 n8 (.edge 7 (.edge 9 n330 n5459) (.color 5 n5461 n5462))) (.edge 8 (.edge 7 (.edge 15 n485 n3201) (.edge 10 n5467 n5468)) n2858)))) (.edge 16 (.edge 2 n8 (.edge 7 (.edge 9 n330 (.edge 8 (.edge 15 n485 n5478) (.color 1 n5452 n5452))) (.edge 8 (.edge 6 (.edge 12 n1103 n4128) (.edge 10 n5484 n5485)) n3552))) (.edge 8 (.edge 6 (.edge 12 n1103 n4305) (.edge 7 (.edge 15 n485 n4305) n4305)) (.witness 19)))))
private def n5503 : Certificate := (.edge 10 (.edge 19 n76 n4669) (.color 1 (.color 2 n903 n5053) (.color 2 n5053 n905)))
private def n5506 : Certificate := (.color 1 n3297 n3297)
private def n5507 : Certificate := (.edge 20 n35 n5506)
private def n5512 : Certificate := (.color 8 (.witness 76) (.witness 51))
private def n5525 : Certificate := (.color 9 (.witness 76) (.witness 51))
private def n5530 : Certificate := (.edge 8 (.edge 6 (.edge 12 n1103 (.edge 9 (.edge 13 n1247 (.edge 7 (.edge 15 n485 (.edge 16 n330 n5503)) (.edge 10 (.edge 19 n76 n5507) n632))) n5512)) (.edge 7 (.edge 15 n485 (.edge 9 (.edge 16 n330 (.edge 10 (.edge 19 n76 n3621) (.color 1 n2150 n2150))) (.color 7 n5512 n5512))) (.color 8 (.color 9 (.witness 76) (.color 10 n29 n24)) (.color 9 (.color 10 n29 n24) (.witness 51))))) (.edge 9 (.edge 6 (.edge 13 n1247 n5525) (.color 7 n5525 n5525)) (.witness 51)))
private def n5538 : Certificate := (.color 4 (.color 9 n211 (.color 20 (.witness 3) (.witness 124))) (.color 9 (.color 20 (.witness 3) (.witness 124)) n212))
private def n5541 : Certificate := (.edge 13 n7 n4508)
private def n5544 : Certificate := (.color 2 (.color 3 (.witness 34) n4508) (.color 3 n4508 (.witness 93)))
private def n5550 : Certificate := (.edge 15 n5 n3297)
private def n5555 : Certificate := (.color 10 (.witness 60) (.witness 67))
private def n5561 : Certificate := (.edge 13 n7 (.edge 3 (.edge 15 n5 (.color 6 (.color 8 (.witness 65) n5555) (.color 8 n5555 n13))) n524))
private def n5562 : Certificate := (.color 3 (.witness 42) (.witness 85))
private def n5563 : Certificate := (.color 2 n5562 n5562)
private def n5566 : Certificate := (.color 2 (.color 16 n440 n4996) (.color 16 n4996 n441))
private def n5569 : Certificate := (.edge 17 (.edge 20 n44 n2270) (.color 6 n5512 n5512))
private def n5573 : Certificate := (.color 4 (.color 16 n440 n3559) (.color 16 n3559 n441))
private def n5577 : Certificate := (.edge 20 n44 n5191)
private def n5578 : Certificate := (.color 6 n1176 n1176)
private def n5586 : Certificate := (.edge 12 n1103 (.edge 19 n76 (.edge 7 (.edge 15 n485 (.edge 17 n305 (.edge 9 (.edge 13 n1247 (.edge 16 n330 n5538)) (.edge 4 (.edge 1 n5541 n5544) n212)))) (.edge 9 (.edge 13 n1247 (.edge 20 n35 (.edge 2 (.edge 3 n5550 n5506) (.witness 11)))) (.edge 2 (.edge 4 (.edge 16 n8 (.edge 1 n5561 n5563)) (.edge 3 (.edge 15 n5 n5566) (.edge 16 n5569 n524))) (.edge 1 (.edge 4 (.edge 13 n7 n5573) (.color 15 n3328 n3328)) (.edge 16 (.edge 17 n5577 n5578) n5562)))))))
private def n5594 : Certificate := (.edge 12 n4 (.edge 4 (.edge 16 n8 (.color 6 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13))) n166))
private def n5599 : Certificate := (.color 2 (.color 15 n577 n4346) (.color 15 n4346 n578))
private def n5603 : Certificate := (.edge 17 (.edge 19 n83 n2270) (.color 6 n5525 n5525))
private def n5609 : Certificate := (.edge 19 n83 n5191)
private def n5610 : Certificate := (.color 6 n1290 n1290)
private def n5619 : Certificate := (.edge 4 n8 (.color 10 n5229 n5229))
private def n5623 : Certificate := (.edge 1 (.edge 4 (.edge 13 n7 n2550) (.color 2 (.color 15 (.witness 68) n5229) (.color 15 n5229 (.witness 59)))) (.color 6 n2564 n2564))
private def n5630 : Certificate := (.edge 1 (.edge 3 (.edge 12 n4 (.color 1 (.color 6 n1735 (.color 13 (.witness 11) (.witness 116))) (.color 6 (.color 13 (.witness 11) (.witness 116)) n1738))) (.edge 4 (.edge 13 n7 n5334) n2270)) n5191)
private def n5637 : Certificate := (.edge 3 (.edge 12 n4 (.color 1 (.color 3 (.witness 42) n4200) (.color 3 n4200 (.witness 85)))) (.edge 4 (.edge 13 n7 n2550) n4136))
private def n5643 : Certificate := (.edge 1 (.edge 13 n7 n3332) n1750)
private def n5646 : Certificate := (.edge 3 (.edge 12 n4 n1989) (.color 2 (.color 16 (.witness 68) n5229) (.color 16 n5229 (.witness 59))))
private def n5647 : Certificate := (.color 6 (.color 12 n38 n1983) (.color 12 n1983 n37))
private def n5661 : Certificate := (.edge 13 n7 (.edge 16 n8 (.color 6 (.color 7 (.witness 65) n5555) (.color 7 n5555 n13))))
private def n5664 : Certificate := (.color 1 (.color 2 (.witness 50) n5388) (.color 2 n5388 (.witness 77)))
private def n5667 : Certificate := (.color 1 (.witness 50) (.witness 77))
private def n5670 : Certificate := (.color 2 (.witness 50) n5452)
private def n5671 : Certificate := (.color 2 n5452 (.witness 77))
private def n5676 : Certificate := (.edge 9 (.edge 13 (.triangle 17) (.edge 20 n35 (.edge 7 (.edge 16 n330 (.edge 17 n305 (.edge 3 (.edge 1 n4769 n4770) (.witness 19)))) (.edge 2 (.edge 3 (.edge 15 n5 (.edge 1 n5594 n3079)) (.edge 4 (.edge 16 n8 n5599) (.edge 15 n5603 n166))) (.edge 1 (.edge 3 (.edge 12 n4 n4156) n3552) (.edge 15 (.edge 17 n5609 n5610) n3089)))))) (.edge 17 (.edge 7 n305 (.edge 15 (.edge 19 (.triangle 32) (.edge 2 (.edge 3 n5 (.edge 16 n5619 n5623)) (.edge 16 (.edge 20 n44 n5630) (.edge 1 n5637 n1746)))) (.edge 16 (.edge 20 n44 (.edge 4 (.edge 2 n8 n5643) (.edge 1 n5646 n5647))) (.edge 1 (.edge 3 (.edge 12 n4 n244) n244) (.witness 58))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 n5661 n5664)) n5667)) (.color 1 (.color 2 (.witness 50) n5452) (.color 2 n5452 (.witness 77)))) n2575)))
private def n5679 : Certificate := (.edge 12 n4 n3015)
private def n5688 : Certificate := (.edge 16 n8 (.edge 3 (.edge 12 n4 (.color 7 (.color 8 (.witness 65) n5555) (.color 8 n5555 n13))) (.color 1 n2505 n2505)))
private def n5693 : Certificate := (.edge 14 (.edge 20 n36 n734) (.color 7 n5512 n5512))
private def n5700 : Certificate := (.edge 20 n36 n5199)
private def n5701 : Certificate := (.color 7 n1176 n1176)
private def n5713 : Certificate := (.edge 15 n5 (.edge 4 (.edge 13 n7 (.color 7 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13))) (.color 1 n1962 n1962)))
private def n5718 : Certificate := (.color 1 (.color 12 n1334 n4369) (.color 12 n4369 n1337))
private def n5721 : Certificate := (.edge 14 (.edge 19 n77 n734) (.color 7 n5525 n5525))
private def n5725 : Certificate := (.color 3 (.color 12 n1334 n3182) (.color 12 n3182 n1337))
private def n5728 : Certificate := (.edge 19 n77 n5199)
private def n5729 : Certificate := (.color 7 n1290 n1290)
private def n5736 : Certificate := (.edge 13 n7 n234)
private def n5740 : Certificate := (.edge 13 (.edge 14 (.edge 20 n36 n413) n5664) (.color 1 n234 n234))
private def n5747 : Certificate := (.edge 12 (.edge 14 (.edge 19 n77 n554) (.color 1 n5670 n5671)) (.color 1 n234 n234))
private def n5751 : Certificate := (.color 10 n5063 n5063)
private def n5762 : Certificate := (.edge 14 (.edge 12 (.edge 19 n77 n3967) (.edge 13 (.edge 20 n36 n3786) n234)) n2575)
private def n5766 : Certificate := (.edge 12 (.edge 19 n77 (.color 12 n3782 n3782)) (.edge 13 (.edge 20 n36 n413) n234))
private def n5776 : Certificate := (.edge 12 (.edge 19 n77 (.edge 13 (.edge 20 n36 n2858) n554)) (.color 4 (.color 13 (.witness 72) n3695) (.color 13 n3695 (.witness 55))))
private def n5784 : Certificate := (.edge 8 (.edge 15 n485 (.edge 19 n76 (.edge 9 (.edge 16 n330 (.edge 20 n35 (.edge 1 (.edge 3 n5679 n3015) (.witness 7)))) (.edge 1 (.edge 4 (.edge 13 n7 (.edge 2 n5688 n3453)) (.edge 3 (.edge 12 n4 n4987) (.edge 13 n5693 n3443))) (.edge 2 (.edge 4 (.edge 16 n8 n3967) (.color 12 n3782 n3782)) (.edge 13 (.edge 14 n5700 n5701) n1395)))))) (.edge 9 (.edge 16 n330 (.edge 20 n35 (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 n5713 n3635)) (.edge 4 (.edge 13 n7 n5718) (.edge 12 n5721 n4021))) (.edge 2 (.edge 3 (.edge 15 n5 n5725) n2858) (.edge 12 (.edge 14 n5728 n5729) n3777))))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 n5736 n5740)) n418)) (.edge 4 (.edge 13 n7 (.edge 2 (.edge 16 n8 n5747) (.color 1 n558 n558))) (.edge 14 (.edge 12 (.edge 19 n77 n5751) (.color 1 n5064 n5065)) (.witness 51)))) (.edge 2 (.edge 3 (.edge 15 n5 (.edge 4 (.edge 16 n8 n5762) (.edge 14 n5766 n2575))) (.edge 4 (.edge 16 n8 (.edge 14 n5776 n2575)) (.color 12 n5064 n5065))) (.color 12 (.color 13 n233 n1437) (.color 13 n1437 n232))))))
private def n5793 : Certificate := (.edge 2 (.edge 15 n5 (.edge 4 n5736 n5664)) n5667)
private def n5800 : Certificate := (.edge 2 (.edge 16 n8 n5599) n3552)
private def n5806 : Certificate := (.edge 3 n5 (.edge 4 (.edge 16 n8 n2858) n5525))
private def n5809 : Certificate := (.edge 16 n8 n2071)
private def n5816 : Certificate := (.edge 16 n8 n4021)
private def n5819 : Certificate := (.edge 13 n7 n749)
private def n5832 : Certificate := (.edge 8 n76 (.edge 20 (.edge 9 n35 (.edge 14 (.edge 12 n77 (.edge 13 n36 (.edge 17 (.edge 15 n83 n229) n234))) (.edge 17 (.edge 15 n83 (.edge 16 n44 n244)) (.edge 1 (.edge 3 (.edge 12 n4 n5793) (.color 1 n5670 n5671)) n2575)))) (.edge 12 (.edge 14 n77 (.edge 1 (.edge 3 n4 (.edge 4 (.edge 13 n7 n5800) (.color 12 n255 n256))) (.edge 15 (.edge 17 n83 (.edge 2 n5806 n1290)) (.edge 2 (.edge 4 n5809 n1091) (.color 3 n5242 n5243))))) (.edge 15 (.edge 17 n83 (.edge 2 (.edge 3 n5 (.edge 4 n5816 n2120)) (.edge 1 (.edge 4 n5819 n171) (.color 3 n5077 n5078)))) (.edge 4 (.edge 1 (.edge 13 n7 n568) (.color 2 (.color 3 n567 n568) (.color 3 n568 n570))) n37)))))
private def n5833 : Certificate := (.edge 2 (.edge 15 n5 n5566) (.color 15 n3328 n3328))
private def n5839 : Certificate := (.edge 4 n8 (.edge 3 (.edge 15 n5 n4845) n5512))
private def n5842 : Certificate := (.edge 15 n5 n2591)
private def n5849 : Certificate := (.edge 15 n5 n3443)
private def n5852 : Certificate := (.color 2 (.color 15 (.witness 38) n224) (.color 15 n224 (.witness 89)))
private def n5855 : Certificate := (.edge 12 n4 n745)
private def n5869 : Certificate := (.edge 16 n8 (.color 8 (.color 9 (.witness 65) n5555) (.color 9 n5555 n13)))
private def n5872 : Certificate := (.color 2 n1735 (.color 3 (.witness 14) (.witness 113)))
private def n5873 : Certificate := (.color 2 (.color 3 (.witness 14) (.witness 113)) n1738)
private def n5882 : Certificate := (.edge 20 (.edge 9 n35 (.edge 13 (.edge 14 n36 (.edge 1 (.edge 4 n7 (.edge 3 (.edge 12 n4 n5833) n285)) (.edge 16 (.edge 17 n44 (.edge 2 n5839 n1176)) (.edge 2 (.edge 3 n5842 n2564) (.color 4 n5282 n5283))))) (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 (.edge 3 n5849 n5852)) (.edge 1 (.edge 3 n5855 n548) (.color 4 n5135 n5136)))) (.edge 3 (.edge 1 (.edge 12 n4 n430) (.color 2 n430 n430)) n78)))) (.edge 1 (.edge 3 (.edge 12 n4 (.edge 2 (.edge 15 n5 (.edge 4 (.edge 13 n7 n5869) (.color 1 n5872 n5873))) n5337)) (.color 1 (.color 2 n1735 (.color 4 (.witness 14) (.witness 113))) (.color 2 (.color 4 (.witness 14) (.witness 113)) n1738))) n5176))
private def n5887 : Certificate := (.color 16 (.witness 83) (.color 20 (.witness 12) (.witness 115)))
private def n5888 : Certificate := (.color 16 (.color 20 (.witness 12) (.witness 115)) (.witness 44))
private def n5895 : Certificate := (.edge 9 n330 n5229)
private def n5900 : Certificate := (.edge 17 (.edge 19 n83 (.color 1 (.color 12 n182 n4494) (.color 12 n4494 n185))) n793)
private def n5903 : Certificate := (.edge 17 (.edge 20 n44 (.color 1 n4331 n4331)) n793)
private def n5918 : Certificate := (.edge 4 n8 (.edge 14 (.edge 19 n77 (.edge 17 (.edge 20 n44 n734) n3443)) (.edge 17 (.edge 20 n44 (.color 1 (.witness 24) (.witness 103))) n793)))
private def n5923 : Certificate := (.edge 14 (.edge 19 n77 (.color 7 n584 n585)) (.color 4 (.color 16 n637 n599) (.color 16 n599 n639)))
private def n5926 : Certificate := (.color 12 (.witness 67) (.witness 60))
private def n5933 : Certificate := (.edge 16 (.edge 20 n44 (.edge 2 (.edge 4 n8 (.color 2 (.color 16 n637 n275) (.color 16 n275 n639))) n3025)) n3993)
private def n5938 : Certificate := (.color 9 (.color 16 n79 n278) (.color 16 n278 n78))
private def n5940 : Certificate := (.edge 20 n44 n5337)
private def n5941 : Certificate := (.color 1 n2920 n2920)
private def n5951 : Certificate := (.edge 2 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.color 1 (.color 6 (.witness 24) n4331) (.color 6 n4331 (.witness 103)))) n166)) n4404)
private def n5953 : Certificate := (.color 6 n1454 n5926)
private def n5954 : Certificate := (.color 6 n5926 n1455)
private def n5960 : Certificate := (.color 6 (.color 7 n29 n5525) (.color 7 n5525 n24))
private def n5962 : Certificate := (.edge 9 n330 n5667)
private def n5965 : Certificate := (.color 1 (.color 6 n386 n2920) (.color 6 n2920 n389))
private def n5968 : Certificate := (.color 19 (.witness 44) (.witness 83))
private def n5985 : Certificate := (.edge 13 (.edge 4 n7 (.edge 6 (.edge 8 n1103 (.edge 9 n1247 (.edge 14 (.edge 19 n77 (.color 13 n5887 n5888)) n5229))) (.edge 14 (.edge 19 n77 (.edge 20 n36 n734)) (.edge 7 (.edge 15 (.edge 8 n485 (.edge 16 n5895 n5900)) (.edge 16 (.edge 9 n330 n5903) n3993)) n275)))) (.edge 8 (.edge 6 n1103 (.edge 7 (.edge 15 n485 (.edge 16 (.edge 9 n330 (.edge 2 n5918 n5923)) (.color 1 n5926 n5926))) (.edge 19 (.edge 14 n77 (.edge 17 (.edge 15 n83 n5933) (.color 1 n2554 n2555))) (.edge 16 (.edge 2 (.edge 4 n8 n5938) (.edge 17 n5940 n5941)) n4647)))) (.edge 19 (.edge 14 n77 (.edge 17 (.edge 15 n83 (.edge 16 (.edge 20 n44 n5951) (.color 1 n5953 n5954))) (.edge 16 (.edge 2 (.edge 4 n8 n5960) (.edge 7 n5962 n5965)) (.color 12 (.color 15 n261 n5968) (.color 15 n5968 n260))))) (.edge 16 (.edge 2 (.edge 4 n8 (.color 9 n4556 n4556)) (.edge 7 (.edge 9 n330 (.color 4 n4556 n4556)) (.color 15 n4556 n4556))) (.witness 44)))))
private def n5989 : Certificate := (.edge 3 n5 (.edge 17 (.edge 19 n83 (.color 9 n4556 n4556)) (.color 6 n2292 n2292)))
private def n5991 : Certificate := (.edge 14 (.edge 19 n77 (.color 2 (.color 16 n456 n1833) (.color 16 n1833 n459))) (.color 9 (.color 16 n243 n2029) (.color 16 n2029 n242)))
private def n5996 : Certificate := (.edge 19 (.edge 14 n77 (.edge 15 n83 n3089)) n5191)
private def n6004 : Certificate := (.edge 2 (.edge 3 n5 (.color 12 (.color 15 n261 n5968) (.color 15 n5968 n260))) (.color 6 (.color 7 n386 n1290) (.color 7 n1290 n389)))
private def n6016 : Certificate := (.edge 2 (.edge 4 n8 n5124) (.color 6 (.color 12 n233 n1437) (.color 12 n1437 n232)))
private def n6024 : Certificate := (.edge 19 n83 (.color 6 (.color 12 n182 n4494) (.color 12 n4494 n185)))
private def n6035 : Certificate := (.edge 8 n1103 (.edge 9 (.edge 13 n1247 (.edge 16 (.edge 7 n330 (.edge 2 (.edge 4 n8 (.edge 15 n5989 n5991)) (.edge 17 (.edge 20 n44 n5996) (.color 6 n2920 n2920)))) (.edge 19 (.edge 14 n77 (.edge 15 (.edge 17 n83 n6004) n3854)) (.color 2 n4781 n4781)))) (.edge 14 (.edge 19 n77 (.edge 20 (.edge 13 n36 (.edge 16 (.edge 17 n44 n6016) (.color 2 n4781 n4781))) n1953)) (.edge 2 (.edge 15 (.edge 3 n5 (.edge 16 (.edge 4 n8 n5229) (.edge 17 n6024 n2575))) (.edge 16 (.edge 4 n8 (.edge 17 n4877 n2575)) n3854)) n1636))))
private def n6040 : Certificate := (.edge 7 (.edge 9 n330 (.edge 15 n5094 n1221)) (.edge 3 (.edge 15 n5 n2415) n2292))
private def n6044 : Certificate := (.edge 9 n330 (.edge 8 (.edge 15 n485 n1395) n558))
private def n6048 : Certificate := (.color 7 n4647 n4647)
private def n6050 : Certificate := (.edge 8 n485 n4781)
private def n6053 : Certificate := (.color 4 (.color 9 n429 n5134) (.color 9 n5134 n432))
private def n6061 : Certificate := (.edge 16 (.edge 4 n8 n734) (.color 12 n4494 n4494))
private def n6065 : Certificate := (.edge 9 n330 n4331)
private def n6068 : Certificate := (.color 14 n1454 n1455)
private def n6105 : Certificate := (.edge 14 (.edge 19 n77 (.edge 20 (.edge 13 n36 (.edge 16 (.edge 17 n44 (.edge 2 (.edge 4 n8 n6040) (.edge 7 n6044 n2920))) (.edge 15 (.edge 2 (.edge 3 n5 n6048) (.edge 7 n6050 n6053)) n5926))) (.edge 2 (.edge 15 (.edge 3 n5 (.edge 7 (.edge 8 n485 n6061) n5176)) (.edge 16 (.edge 4 n8 (.edge 7 n6065 n5176)) (.color 12 (.color 13 n261 n6068) (.color 13 n6068 n260)))) n5199))) (.edge 15 (.edge 2 (.edge 3 n5 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 8 n485 n5895) n275)) (.edge 7 (.edge 8 n485 (.color 12 n3933 n3933)) (.color 2 n3933 n3933)))) (.edge 7 (.edge 8 n485 (.edge 16 (.edge 9 n330 n1636) (.color 7 n3933 n3933))) (.color 15 (.color 16 n1455 (.color 17 n386 n389)) (.color 16 (.color 17 n386 n389) n1454)))) (.edge 16 (.edge 2 (.edge 4 n8 (.edge 7 (.edge 9 n330 (.color 13 n3106 n3106)) (.color 2 n3106 n3106))) (.color 7 n3106 n3106)) n1454)))
private def n6109 : Certificate := (.color 17 n386 n5076)
private def n6110 : Certificate := (.color 17 n5076 n389)
private def n6111 : Certificate := (.color 14 n6109 n6110)
private def n6118 : Certificate := (.color 3 (.color 15 n590 (.color 19 n365 n364)) (.color 15 (.color 19 n365 n364) n591))
private def n6120 : Certificate := (.color 6 n3770 n3770)
private def n6132 : Certificate := (.edge 3 n5 (.edge 7 (.edge 8 n485 (.edge 17 (.edge 19 n83 n1953) n3921)) (.color 2 (.color 15 n590 (.color 17 (.witness 21) (.witness 106))) (.color 15 (.color 17 (.witness 21) (.witness 106)) n591))))
private def n6134 : Certificate := (.edge 7 (.edge 8 n485 n6118) (.edge 17 n5609 n1704))
private def n6136 : Certificate := (.color 3 n590 n4311)
private def n6137 : Certificate := (.color 3 n4311 n591)
private def n6147 : Certificate := (.edge 7 (.edge 8 n485 (.edge 17 (.edge 19 n83 (.color 6 n182 n185)) n2575)) (.color 8 (.color 15 n243 n2776) (.color 15 n2776 n242)))
private def n6152 : Certificate := (.edge 8 n485 (.color 7 (.color 15 n243 n1636) (.color 15 n1636 n242)))
private def n6155 : Certificate := (.edge 17 (.edge 19 n83 n5562) (.color 6 n386 n389))
private def n6165 : Certificate := (.edge 7 (.edge 8 n485 (.color 14 n3951 n3951)) (.edge 17 (.edge 19 n83 n5176) n3794))
private def n6169 : Certificate := (.edge 8 n485 (.edge 17 (.edge 19 n83 n5199) n3777))
private def n6172 : Certificate := (.color 13 (.witness 67) (.witness 60))
private def n6181 : Certificate := (.edge 1 n7 (.edge 16 (.edge 2 n8 (.edge 9 (.edge 7 n330 (.edge 6 (.triangle 17) (.edge 20 (.edge 17 n44 n3770) (.color 14 n6109 n6110)))) (.edge 20 (.edge 17 n44 (.edge 14 (.triangle 30) (.color 6 n1177 n1178))) (.edge 15 (.edge 7 (.edge 8 n485 n6118) (.edge 17 n5609 n6120)) n1598)))) (.edge 6 (.edge 9 (.triangle 17) (.edge 14 (.edge 20 (.triangle 30) (.edge 15 (.edge 2 n6132 n6134) (.color 2 n6136 n6137))) (.edge 15 (.edge 2 (.edge 3 n5 n6147) (.edge 7 n6152 n6155)) n3854))) (.edge 14 (.edge 20 (.triangle 30) (.edge 15 (.edge 2 (.edge 3 n5 n6165) (.edge 7 n6169 n6111)) n6172)) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n3933 n3933)) (.color 7 n3933 n3933)) (.witness 56))))))
private def n6187 : Certificate := (.edge 14 (.edge 20 n36 (.edge 17 (.edge 19 n83 n734) n4021)) (.edge 17 (.edge 19 n83 (.color 1 n182 n185)) n793))
private def n6189 : Certificate := (.edge 20 n36 (.color 7 n447 n448))
private def n6192 : Certificate := (.color 3 (.color 15 n637 n464) (.color 15 n464 n639))
private def n6204 : Certificate := (.edge 19 n83 (.edge 2 (.edge 3 n5 (.color 2 (.color 15 n637 n275) (.color 15 n275 n639))) n842))
private def n6225 : Certificate := (.edge 3 n5 (.edge 7 (.edge 8 n485 (.color 1 (.color 6 n182 n4494) (.color 6 n4494 n185))) n524))
private def n6233 : Certificate := (.color 7 n29 n5512)
private def n6234 : Certificate := (.color 7 n5512 n24)
private def n6238 : Certificate := (.color 6 n386 n3770)
private def n6239 : Certificate := (.color 6 n3770 n389)
private def n6258 : Certificate := (.edge 9 (.edge 6 n1247 (.edge 7 (.edge 16 n330 (.edge 15 (.edge 8 n485 (.edge 2 (.edge 3 n5 n6187) (.edge 14 n6189 n6192))) (.color 1 n6172 n6172))) (.edge 20 (.edge 14 n36 (.edge 17 (.edge 16 n44 (.edge 15 n6204 n3993)) (.color 1 (.color 2 n386 n387) (.color 2 n387 n389)))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n255 n256)) (.edge 17 (.edge 19 n83 n5337) (.color 1 n3770 n3770))) n216)))) (.edge 20 (.edge 14 n36 (.edge 17 (.edge 16 n44 (.edge 15 (.edge 19 n83 (.edge 2 n6225 n4941)) (.color 1 (.color 6 n1454 n6172) (.color 6 n6172 n1455)))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 6 n6233 n6234)) (.edge 7 (.edge 8 n485 n5667) (.color 1 n6238 n6239))) (.color 3 (.color 8 (.witness 76) (.color 19 n212 n211)) (.color 8 (.color 19 n212 n211) (.witness 51)))))) (.edge 15 (.edge 2 (.edge 3 n5 (.color 8 n4355 n4355)) (.edge 7 (.edge 8 n485 (.color 3 n4355 n4355)) n4355)) (.witness 28))))
private def n6260 : Certificate := (.edge 19 n83 n4556)
private def n6263 : Certificate := (.color 1 (.color 6 (.witness 72) n5063) (.color 6 n5063 (.witness 55)))
private def n6271 : Certificate := (.color 15 (.witness 67) (.witness 60))
private def n6287 : Certificate := (.edge 2 (.edge 3 n5 (.edge 16 (.edge 4 n8 (.edge 7 (.edge 8 n485 (.edge 9 n330 (.edge 17 n6260 n6263))) (.edge 17 (.edge 19 n83 (.edge 20 n44 n2270)) n632))) (.color 8 n6271 n6271))) (.edge 7 (.edge 8 n485 (.edge 16 (.edge 9 n330 (.edge 17 (.edge 19 n83 (.edge 20 n44 n366)) n1710)) (.color 7 n6271 n6271))) (.color 15 (.color 16 n261 (.color 17 (.witness 52) (.witness 75))) (.color 16 (.color 17 (.witness 52) (.witness 75)) n260))))
private def n6288 : Certificate := (.color 16 (.witness 67) (.witness 60))
private def n6293 : Certificate := (.edge 16 (.edge 2 (.edge 4 n8 (.color 9 n6288 n6288)) (.color 7 n6288 n6288)) n260)
private def n6301 : Certificate := (.edge 0 (.edge 1 (.edge 6 (.triangle 0) (.edge 2 (.edge 7 (.triangle 1) (.edge 11 (.triangle 5) (.edge 3 (.edge 8 n3 n65) (.edge 4 n104 n290)))) (.edge 3 (.edge 8 n3 (.edge 12 (.triangle 6) (.edge 4 n329 n480))) (.edge 4 (.edge 9 (.triangle 3) (.edge 13 n7 n615)) (.edge 5 (.edge 10 n10 n710) (.edge 15 n869 n1095)))))) (.edge 7 (.edge 2 (.triangle 1) (.edge 8 (.edge 15 (.triangle 19) (.edge 3 n3 (.edge 9 n1130 n1243))) (.edge 9 (.edge 16 (.triangle 20) (.edge 4 n6 n1357)) (.edge 10 (.edge 17 n305 n1444) (.edge 11 n1545 n1650))))) (.edge 3 (.edge 8 n3 (.edge 4 (.edge 18 (.triangle 12) (.edge 9 n6 n1759)) (.edge 5 (.edge 19 n295 n1842) (.edge 15 n1941 n2040)))) (.edge 9 (.edge 4 n6 (.edge 10 (.edge 20 n35 n2105) (.edge 13 n2176 n2298))) (.edge 5 (.edge 10 n10 (.edge 17 n2379 n2488)) (.edge 12 (.edge 14 n2541 n2628) (.edge 16 n2745 n2784))))))) (.edge 11 (.edge 12 (.edge 15 (.triangle 25) (.edge 13 (.edge 16 (.triangle 26) (.edge 18 (.triangle 28) (.edge 14 n2806 n2880))) (.edge 14 (.edge 17 (.triangle 27) (.edge 19 n77 n2951)) (.edge 1 (.edge 2 n2 n3029) (.edge 6 n3093 n3284))))) (.edge 16 (.edge 13 (.triangle 26) (.edge 17 (.edge 20 (.triangle 33) (.edge 14 n306 n3343)) (.edge 2 (.edge 4 n8 n3413) (.edge 7 n3460 n3573)))) (.edge 14 (.edge 17 n306 (.edge 1 (.edge 5 n11 n3642) (.edge 6 n3694 n3799))) (.edge 2 (.edge 1 n2 (.edge 3 n3863 n3958)) (.edge 7 (.edge 6 n1102 n4060) (.edge 19 n4189 n4224)))))) (.edge 18 (.edge 19 (.edge 20 (.triangle 34) (.edge 3 (.edge 4 (.triangle 12) (.edge 5 n295 n4285)) (.edge 8 (.edge 9 n105 n4327) (.edge 12 n4354 n4477)))) (.edge 4 (.edge 3 (.triangle 12) (.edge 13 (.edge 1 n7 n4554) (.edge 16 n4596 n4665))) (.edge 9 (.edge 8 n105 (.edge 13 n4710 n4795)) (.edge 12 (.edge 13 n106 n4897) (.edge 15 n4961 n5004))))) (.edge 5 (.edge 14 (.edge 1 n11 (.edge 19 (.edge 3 n295 n5086) (.edge 20 n5144 n5204))) (.edge 17 (.edge 2 (.triangle 11) (.edge 19 n5251 n5347)) (.edge 3 (.edge 19 n295 n5439) (.edge 4 n5498 n5530)))) (.edge 10 (.edge 6 (.edge 14 (.triangle 18) (.edge 8 n5586 n5676)) (.edge 7 (.edge 17 n305 n5784) (.edge 19 n5832 n5882))) (.edge 12 (.edge 1 (.edge 3 n4 n5985) (.edge 6 n6035 n6105)) (.edge 13 (.edge 4 n6181 n6258) (.edge 15 n6287 n6293))))))))
def masterCertificate := n6301
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem master_pass : check masterCertificate 0 0 0 0 = true := by decide +kernel
theorem finite_extension (g red : Nat → Bool) (ht : TriangleFree g) :
    ∃ c : Fin 128, Good g red c.val := by
  apply check_sound masterCertificate g red ht 0 0 0 0 <;>
    first | exact master_pass | intro i hi; simp at hi
private def rank (a b : Fin 7) : Nat :=
  a.val * (13 - a.val) / 2 + (b.val - a.val - 1)
private def coded (f : Fin 7 → Fin 7 → Bool) (i : Nat) : Bool :=
  let p := pairs[i]!
  f p.1 p.2
private theorem pair_spec : ∀ a b : Fin 7, a < b → pairs[rank a b]! = (a,b) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem red_spec : ∀ c : Fin 128, ∀ a b : Fin 7, a < b →
    redMasks[c.val]!.testBit (rank a b) = (c.val.testBit a.val && c.val.testBit b.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem blue_spec : ∀ c : Fin 128, ∀ a b : Fin 7, a < b →
    redMasks[127 ^^^ c.val]!.testBit (rank a b) = (!c.val.testBit a.val && !c.val.testBit b.val) := by
  decide +kernel
private theorem tri_spec : ∀ j : Fin 35,
    let p := triples[j.val]!
    let a := p.1; let b := p.2.1; let c := p.2.2
    a < b ∧ b < c ∧ a < c ∧ triMasks[j.val]!.testBit (rank a b) = true ∧
      triMasks[j.val]!.testBit (rank a c) = true ∧ triMasks[j.val]!.testBit (rank b c) = true := by
  decide +kernel
private theorem coded_pair (f : Fin 7 → Fin 7 → Bool) {a b} (hab : a < b) :
    coded f (rank a b) = f a b := by simp [coded, pair_spec a b hab]
theorem link_extension (g red : Fin 7 → Fin 7 → Bool)
    (ht : ∀ a b c : Fin 7, a < b → b < c → g a b = true → g a c = true →
      g b c = true → False) :
    ∃ col : Fin 7 → Bool, ∀ a b : Fin 7, a < b → g a b = true →
      ¬ (red a b = col a ∧ red a b = col b) := by
  have htf : TriangleFree (coded g) := by
    intro j hj
    obtain ⟨hab, hbc, hac, t₁, t₂, t₃⟩ := tri_spec j
    exact ht _ _ _ hab hbc ((coded_pair g hab).symm.trans (hj _ t₁))
      ((coded_pair g hac).symm.trans (hj _ t₂)) ((coded_pair g hbc).symm.trans (hj _ t₃))
  obtain ⟨c, hred, hblue⟩ := finite_extension (coded g) (coded red) htf
  refine ⟨fun v => c.val.testBit v.val, ?_⟩
  intro a b hab hedge hbad
  obtain ⟨ha,hb⟩ := hbad
  change red a b = c.val.testBit a.val at ha
  change red a b = c.val.testBit b.val at hb
  have hg := (coded_pair g hab).trans hedge
  cases h : red a b with
  | true =>
    have hbits : redMasks[c.val]!.testBit (rank a b) = true := by
      rw [red_spec c a b hab, ← ha, ← hb, h]
      rfl
    have impossible := (coded_pair red hab).symm.trans (hred _ hbits hg)
    simp [h] at impossible
  | false =>
    have hbits : redMasks[127 ^^^ c.val]!.testBit (rank a b) = true := by
      rw [blue_spec c a b hab, ← ha, ← hb, h]
      rfl
    have impossible := (coded_pair red hab).symm.trans (hblue _ hbits hg)
    simp [h] at impossible
end Erdos151Local.Link7
namespace Erdos151Research.CoreDensity
open Finset
open scoped BigOperators
def Bichromatic {E : Type*} (c : E → Bool) (s : Finset E) : Prop :=
  (∃ i ∈ s, c i = true) ∧ ∃ j ∈ s, c j = false
private theorem has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (total : ∑ i ∈ s, z i = 0) (nonzero : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := nonzero
  constructor
  · by_contra! neg
    have sum_neg : ∑ j ∈ s, -z j = 0 := by simp [total]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (neg j hj))).mp sum_neg i hi
    exact hne (neg_eq_zero.mp zero)
  · by_contra! pos
    exact hne ((sum_eq_zero_iff_of_nonneg pos).mp total i hi)
theorem density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (ramsey : ¬ ∃ c : E → Bool, ∀ t, Bichromatic c (row t))
    (minimal : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t → Bichromatic c (row t)) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have trivial : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! all
      exact hne (funext all)
    obtain ⟨c, hc⟩ := minimal e
    let newColor (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply ramsey
    refine ⟨newColor, fun t => ?_⟩
    by_cases zero : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, j, hj, hcj⟩ := hc t (fun h => he (zero e h))
      exact ⟨⟨i, hi, by simp [newColor, zero i hi, hci]⟩,
             ⟨j, hj, by simp [newColor, zero j hj, hcj]⟩⟩
    · push Not at zero
      have total : ∑ i ∈ row t, z i = 0 := congrFun hz t
      obtain ⟨⟨i, hi, hpos⟩, j, hj, hneg⟩ := has_both_signs (row t) z total zero
      exact ⟨⟨i, hi, by simp [newColor, hpos.ne', hpos]⟩,
             ⟨j, hj, by simp [newColor, hneg.ne, hneg.not_gt]⟩⟩
  have inj : Function.Injective A := by
    intro x y hxy
    exact sub_eq_zero.mp (trivial (x-y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj
open SimpleGraph
variable {V : Type*} [DecidableEq V]
def pairs (s : Finset V) : Finset (Sym2 V) := s.sym2.filter (fun e => ¬e.IsDiag)
theorem mk_mem_pairs {a b : V} {s : Finset V} :
    s(a,b) ∈ pairs s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  simp [pairs, and_assoc]
theorem pairs_are_edges (C : SimpleGraph V) {s : Finset V} (hs : C.IsClique s)
    {e : Sym2 V} (he : e ∈ pairs s) : e ∈ C.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_pairs.mp he
    exact hs ha hb hab
def GoodColoring (C : SimpleGraph V) (c : Sym2 V → Bool) : Prop :=
  ∀ t : Finset V, C.IsNClique 3 t → Bichromatic c (pairs t)
def Arrow (C : SimpleGraph V) : Prop := ¬ ∃ c, GoodColoring C c
theorem exists_minimal_core [Finite V] (G : SimpleGraph V) (hG : Arrow G) :
    ∃ C ≤ G, Minimal Arrow C := exists_minimal_le_of_wellFoundedLT Arrow G hG
theorem colorable_below {C D : SimpleGraph V} (hmin : Minimal Arrow C) (hlt : D < C) :
    ∃ c, GoodColoring D c := by
  by_contra notColorable
  exact hlt.not_ge (hmin.2 (show Arrow D from notColorable) hlt.le)
theorem colorable_delete {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ c, GoodColoring (C.deleteEdges {e}) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
  intro eqn
  have absent : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
  rw [eqn] at absent
  exact absent he
theorem triangle_survives_delete {C : SimpleGraph V} {t : Finset V} (htri : C.IsNClique 3 t)
    {e : Sym2 V} (missing : e ∉ pairs t) : (C.deleteEdges {e}).IsNClique 3 t := by
  refine ⟨?_, htri.card_eq⟩
  intro a ha b hb hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨htri.isClique ha hb hab, ?_⟩
  intro eqn
  change s(a,b) = e at eqn
  exact missing (eqn ▸ mk_mem_pairs.mpr ⟨ha,hb,hab⟩)
theorem edge_in_triangle {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ t, C.IsNClique 3 t ∧ e ∈ pairs t := by
  obtain ⟨c, hc⟩ := colorable_delete hmin he
  by_contra! missing
  apply hmin.1
  exact ⟨c, fun t ht => hc t (triangle_survives_delete ht (missing t ht))⟩
theorem colorable_delete_vertex {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {v u : V} (hu : C.Adj v u) : ∃ c, GoodColoring (C.deleteIncidenceSet v) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
  intro eqn
  have impossible : (C.deleteIncidenceSet v).Adj v u := by rwa [eqn]
  exact (SimpleGraph.deleteIncidenceSet_adj.mp impossible).2.1 rfl
theorem minimal_core_density [Fintype V] (C : SimpleGraph V) (hmin : Minimal Arrow C) :
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) := by
  classical
  let E := C.edgeSet
  let T := C.cliqueSet 3
  let : Fintype E := Fintype.ofFinite E
  let : Fintype T := Fintype.ofFinite T
  let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeSet)
  have hArrow : ¬ ∃ c : E → Bool, ∀ t, Bichromatic c (row t) := by
    rintro ⟨c, hc⟩
    apply hmin.1
    refine ⟨fun e => if h : e ∈ C.edgeSet then c ⟨e,h⟩ else false, ?_⟩
    intro t ht
    obtain ⟨⟨e, he, ce⟩, f, hf, cf⟩ := hc ⟨t,ht⟩
    exact ⟨⟨e.val, Finset.mem_subtype.mp he, by simpa [e.property] using ce⟩,
           ⟨f.val, Finset.mem_subtype.mp hf, by simpa [f.property] using cf⟩⟩
  have minimal (e : E) : ∃ c : E → Bool, ∀ t, e ∉ row t → Bichromatic c (row t) := by
    obtain ⟨c, hc⟩ := colorable_delete hmin e.property
    refine ⟨fun x => c x.val, ?_⟩
    intro t missing
    have htri : C.IsNClique 3 t.val := t.property
    have survives := triangle_survives_delete htri (fun h => missing (Finset.mem_subtype.mpr h))
    obtain ⟨⟨a, ha, ca⟩, b, hb, cb⟩ := hc t.val survives
    exact ⟨⟨⟨a,pairs_are_edges C htri.isClique ha⟩, Finset.mem_subtype.mpr ha, ca⟩,
           ⟨⟨b,pairs_are_edges C htri.isClique hb⟩, Finset.mem_subtype.mpr hb, cb⟩⟩
  have result := density row hArrow minimal
  simpa only [Nat.card_eq_fintype_card] using result
end Erdos151Research.CoreDensity
namespace Erdos151Research.CoreDensity
open SimpleGraph
variable {V : Type*} [DecidableEq V] {C : SimpleGraph V}
theorem exists_edge_of_arrow (hC : Arrow C) : ∃ u v, C.Adj u v := by
  by_contra! noedges
  apply hC
  refine ⟨fun _ => false, fun t ht => ?_⟩
  obtain ⟨a, b, c, ab, _⟩ := is3Clique_iff.mp ht
  exact (noedges a b ab).elim
theorem core_edge_has_common_neighbor (hmin : Minimal Arrow C) {a b : V} (hab : C.Adj a b) :
    ∃ z, C.Adj z a ∧ C.Adj z b := by
  obtain ⟨t, htri, hp⟩ := edge_in_triangle hmin (e := s(a,b)) hab
  obtain ⟨ha,hb,ne⟩ := mk_mem_pairs.mp hp
  have outside : ¬ t ⊆ {a,b} := by
    intro sub
    have bound := Finset.card_le_card sub
    rw [htri.card_eq, Finset.card_pair ne] at bound
    omega
  obtain ⟨z, hz, hzpair⟩ := Finset.not_subset.mp outside
  have za : z ≠ a := fun eqn => hzpair (eqn ▸ Finset.mem_insert_self _ _)
  have zb : z ≠ b := by intro eqn; apply hzpair; simp [eqn]
  exact ⟨z, htri.isClique hz ha za, htri.isClique hz hb zb⟩
end Erdos151Research.CoreDensity
namespace Erdos151Research.CoreDensity
open SimpleGraph
theorem small_link_extension {V : Type*} [Fintype V] (L : SimpleGraph V) (free : L.CliqueFree 3)
    (size : Fintype.card V ≤ 7) (c : Sym2 V → Bool) :
    ∃ col : V → Bool, ∀ x y, L.Adj x y → ¬ (c s(x,y) = col x ∧ c s(x,y) = col y) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => false, fun x => isEmptyElim x⟩
  | inr h =>
    let e := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb size)
    let back := Function.invFun e
    have left (x : V) : back (e x) = x := Function.leftInverse_invFun e.injective x
    let graph := L.map e
    let red (i j : Fin 7) := c s(back i,back j)
    have hg : graph.CliqueFree 3 := cliqueFree_map_iff.mpr free
    obtain ⟨col,hcol⟩ := Erdos151Local.Link7.link_extension
      (fun i j => decide (graph.Adj i j)) red (by
        intro i j k _ _ h₁ h₂ h₃
        exact hg _ (is3Clique_triple_iff.mpr ⟨of_decide_eq_true h₁, of_decide_eq_true h₂,
          of_decide_eq_true h₃⟩))
    refine ⟨fun x => col (e x), ?_⟩
    intro x y adj
    have mapped : graph.Adj (e x) (e y) := map_adj_apply.mpr adj
    rcases lt_or_gt_of_ne (e.injective.ne adj.ne) with hxy | hyx
    · simpa [red, left] using hcol (e x) (e y) hxy (decide_eq_true mapped)
    · simpa [red, left, Sym2.eq_swap (a := y) (b := x), and_comm] using
        hcol (e y) (e x) hyx (decide_eq_true mapped.symm)
private theorem neighborhood_triangle_free {V : Type*} (C : SimpleGraph V)
    (h4 : C.CliqueFree 4) (v : V) : (C.induce (C.neighborSet v)).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x,y,z,xy,xz,yz,-⟩ := is3Clique_iff.mp ht
  have base : C.IsNClique 3 {x.val,y.val,z.val} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
  apply h4 _ (base.insert (a := v) ?_)
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  obtain rfl | rfl | rfl := hu
  · exact x.property
  · exact y.property
  · exact z.property
private def starColor {V : Type*} [DecidableEq V] (v : V) (atV : V → Bool)
    (base : Sym2 V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => if x = v then atV y else if y = v then atV x else base s(x,y), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Sym2.eq_swap]⟩
private theorem bichromatic_of_ne {E : Type*} (c : E → Bool) {t : Finset E} {e f : E}
    (he : e ∈ t) (hf : f ∈ t) (diff : c e ≠ c f) : Bichromatic c t := by
  cases ce : c e <;> cases cf : c f
  · exact False.elim (diff (ce.trans cf.symm))
  · exact ⟨⟨f,hf,cf⟩,e,he,ce⟩
  · exact ⟨⟨e,he,ce⟩,f,hf,cf⟩
  · exact False.elim (diff (ce.trans cf.symm))
theorem minimal_core_degree {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (h4 : C.CliqueFree 4)
    (hmin : Minimal Arrow C) {v u : V} (nonisolated : C.Adj v u) : 8 ≤ C.degree v := by
  classical
  by_contra! small
  obtain ⟨c,hc⟩ := colorable_delete_vertex hmin nonisolated
  let L := C.induce (C.neighborSet v)
  obtain ⟨col,valid⟩ := small_link_extension L (neighborhood_triangle_free C h4 v)
    (by rw [C.card_neighborSet_eq_degree]; omega)
    (fun p => c (p.map Subtype.val))
  let atV (x : V) := if h : C.Adj v x then col ⟨x,h⟩ else false
  let next := starColor v atV c
  apply hmin.1
  refine ⟨next, fun t ht => ?_⟩
  by_cases mem : v ∈ t
  · have card : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem mem, ht.card_eq]
    obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
    have hx : x ∈ t.erase v := by rw [eq]; simp
    have hy : y ∈ t.erase v := by rw [eq]; simp
    obtain ⟨xv,xt⟩ := Finset.mem_erase.mp hx
    obtain ⟨yv,yt⟩ := Finset.mem_erase.mp hy
    have vx := ht.isClique mem xt xv.symm
    have vy := ht.isClique mem yt yv.symm
    have exy := ht.isClique xt yt xy
    have hdiff := valid ⟨x,vx⟩ ⟨y,vy⟩ exy
    have at_xy : next s(x,y) = c s(x,y) := by simp [next, starColor, xv, yv]
    have at_vx : next s(v,x) = col ⟨x,vx⟩ := by simp [next, starColor, atV, vx]
    have at_vy : next s(v,y) = col ⟨y,vy⟩ := by simp [next, starColor, atV, vy]
    change ¬ (c s(x,y) = col ⟨x,vx⟩ ∧ c s(x,y) = col ⟨y,vy⟩) at hdiff
    rw [← at_xy, ← at_vx, ← at_vy] at hdiff
    have mxy := mk_mem_pairs.mpr (And.intro xt (And.intro yt xy))
    rcases not_and_or.mp hdiff with h | h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,xt,xv.symm⟩) h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,yt,yv.symm⟩) h
  · have survives : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_,ht.card_eq⟩
      intro x hx y hy hxy
      exact deleteIncidenceSet_adj.mpr ⟨ht.isClique hx hy hxy,
        (fun eq => mem (eq ▸ hx)), (fun eq => mem (eq ▸ hy))⟩
    have agrees (e : Sym2 V) (he : e ∈ pairs t) : next e = c e := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx,hy,-⟩ := mk_mem_pairs.mp he
        have xv : x ≠ v := fun eq => mem (eq ▸ hx)
        have yv : y ≠ v := fun eq => mem (eq ▸ hy)
        simp [next, starColor, xv, yv]
    obtain ⟨⟨e,he,ce⟩,f,hf,cf⟩ := hc t survives
    exact ⟨⟨e,he,(agrees e he).trans ce⟩,f,hf,(agrees f hf).trans cf⟩
end Erdos151Research.CoreDensity
namespace Erdos151Research.CoreDensity
open SimpleGraph
theorem bound_of_good_coloring (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool)
    (hc : GoodColoring G c) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let selected (e : Sym2 (Fin n)) : Prop :=
    e ∈ G.edgeSet ∧ (c e = true ∨ ∀ t, G.IsNClique 3 t → e ∉ pairs t)
  let F := fromEdgeSet {e | selected e}
  have hFG : F ≤ G := by
    intro a b hab
    exact hab.1.1
  have free : F.CliqueFree 3 := by
    intro t ht
    have hgt := ht.mono hFG
    obtain ⟨e, he, blue⟩ := (hc t hgt).2
    have edgeF := pairs_are_edges F ht.isClique he
    have inSelected : selected e := by
      rw [SimpleGraph.edgeSet_fromEdgeSet] at edgeF
      exact edgeF.1
    rcases inSelected.2 with red | lone
    · simp [red] at blue
    · exact lone t hgt he
  apply Erdos151Research.ThresholdNine.bound_of_hitting n G F free
  intro s hs
  by_cases large : 3 ≤ s.card
  · obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq large
    have ht : G.IsNClique 3 t := ⟨hs.1.1.subset hts, hcard⟩
    obtain ⟨e, he, red⟩ := (hc t ht).1
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha,hb,hab⟩ := mk_mem_pairs.mp he
      exact ⟨a, hts ha, b, hts hb, (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨⟨ht.isClique ha hb hab, Or.inl red⟩, hab⟩⟩
  · have hcard : s.card = 2 := by have := hs.2; omega
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have gab := hs.1.1 (by simp : a ∈ ({a,b} : Finset _)) (by simp : b ∈ ({a,b} : Finset _)) hab
    refine ⟨a, by simp, b, by simp, (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨gab, Or.inr ?_⟩, hab⟩⟩
    intro t ht he
    obtain ⟨ha,hb,_⟩ := mk_mem_pairs.mp he
    have incl : ({a,b} : Finset _) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have back := hs.1.2 ht.isClique incl
    have card := Finset.card_le_card back
    rw [ht.card_eq, Finset.card_pair hab] at card
    omega
end Erdos151Research.CoreDensity
namespace Erdos151.NeighborhoodExtension
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
def SafeToAdd (U : Finset V) (x : V) : Prop :=
  G.IsIndepSet {y | y ∈ U ∧ G.Adj x y} ∧
    ∀ y ∈ U, G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y
omit [Fintype V] in
private theorem cannot_extend {C : Finset V} (hC : G.IsBigMaximalClique C) (z : V)
    (hz : ∀ a ∈ C, G.Adj z a) : False := by
  have hins : G.IsClique ((insert z C : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hC.1.1, fun a ha _ => hz a ha⟩
  have hzC : z ∈ C := hC.1.2 hins (Finset.subset_insert z C) (Finset.mem_insert_self z C)
  exact G.irrefl (hz z hzC)
theorem safe_independent_union {U T : Finset V}
    (hU : G.IsCliqueTransversal Uᶜ) (hT : G.IsIndepSet (T : Set V))
    (hsafe : ∀ x ∈ T, SafeToAdd (G := G) U x) : G.IsCliqueTransversal (U ∪ T)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  have hsub (a) (ha : a ∈ C) : a ∈ U ∨ a ∈ T := by
    exact Finset.mem_union.mp (Finset.notMem_compl.mp (hmiss a ha))
  obtain ⟨x, hxC, hxoutside⟩ := hU C hC
  have hxT : x ∈ T := (hsub x hxC).resolve_left (Finset.mem_compl.mp hxoutside)
  have hother (a) (ha : a ∈ C) (hxa : x ≠ a) : a ∈ U ∧ G.Adj x a := by
    have hxa' := hC.1.1 hxC ha hxa
    exact ⟨(hsub a ha).resolve_right (fun haT => hT hxT haT hxa hxa'), hxa'⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hC.2
  have hex : ∃ y ∈ C, x ≠ y := by
    by_cases hxa : x = a
    · exact ⟨b, hb, by simpa [hxa] using hab⟩
    · exact ⟨a, ha, hxa⟩
  obtain ⟨y, hyC, hxy⟩ := hex
  obtain ⟨hyU, hxy'⟩ := hother y hyC hxy
  obtain ⟨z, hzx, hzy⟩ := (hsafe x hxT).2 y hyU hxy'
  apply cannot_extend hC z
  intro w hw
  by_cases hxw : x = w
  · simpa [← hxw] using hzx
  by_cases hyw : y = w
  · simpa [← hyw] using hzy
  exact False.elim ((hsafe x hxT).1 ⟨hyU, hxy'⟩ (hother w hw hxw) hyw (hC.1.1 hyC hw hyw))
theorem neighborhood_compl_transversal (v : V) [DecidableRel G.Adj] :
    G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  apply cannot_extend hC v
  intro a ha
  exact (G.mem_neighborFinset v a).mp (Finset.notMem_compl.mp (hmiss a ha))
end Erdos151.NeighborhoodExtension
namespace Erdos151.DenseLink
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
theorem common_neighbors_count {v u : V} (hvu : G.Adj v u) :
    ((G.neighborFinset v).filter (G.Adj u)).card =
      ((G.cliqueFinset 3).filter fun t => v ∈ t ∧ u ∈ t).card := by
  classical
  refine Finset.card_bij (fun x _ => {v, u, x}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, by simp⟩
    exact is3Clique_triple_iff.mpr ⟨hvu, (G.mem_neighborFinset v x).mp hx₁, hx₂⟩
  · intro a ha b _ heq
    obtain ⟨hva, hua⟩ := Finset.mem_filter.mp ha
    have h₁ := ((G.mem_neighborFinset v a).mp hva).ne.symm
    have h₂ := hua.ne.symm
    have hab : a ∈ ({v, u, b} : Finset V) := heq ▸ (by simp)
    simpa [h₁, h₂] using hab
  · intro t ht
    obtain ⟨ht, hvt, hut⟩ := Finset.mem_filter.mp ht
    have htc := mem_cliqueFinset_iff.mp ht
    have hsub : ({v,u} : Finset V) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩
    have hsize : (t \ {v,u}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htc.2]
      simp [hvu.ne]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsize
    have hxt : x ∈ t \ {v,u} := by rw [hx]; simp
    obtain ⟨hxt, hxn⟩ := Finset.mem_sdiff.mp hxt
    have hxv : v ≠ x := by rintro rfl; exact hxn (by simp)
    have hxu : u ≠ x := by rintro rfl; exact hxn (by simp)
    refine ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v x).mpr
      (htc.1 hvt hxt hxv), htc.1 hut hxt hxu⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr
        ⟨hvt, Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hxt⟩⟩
    · rw [htc.2]
      simp [hvu.ne, hxv, hxu]
theorem link_count (v : V) :
    (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      2 * ((G.cliqueFinset 3).filter fun t => v ∈ t).card := by
  classical
  let Ts := (G.cliqueFinset 3).filter fun t => v ∈ t
  calc
    _ = ∑ u ∈ G.neighborFinset v, (Ts.filter fun t => u ∈ t).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [common_neighbors_count G ((G.mem_neighborFinset v u).mp hu)]
      simp [Ts, Finset.filter_filter]
    _ = ∑ t ∈ Ts, ((G.neighborFinset v).filter fun u => u ∈ t).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _t ∈ Ts, 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht, hvt⟩ := Finset.mem_filter.mp ht
      have htc := mem_cliqueFinset_iff.mp ht
      have eqf : (G.neighborFinset v).filter (fun u => u ∈ t) = t.erase v := by
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨htc.1 hvt h.2 h.1.symm, h.2⟩⟩
      rw [eqf, Finset.card_erase_of_mem hvt, htc.2]
    _ = _ := by simp [Ts, Nat.mul_comm]
theorem sum_link_count :
    (∑ v, ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      6 * (G.cliqueFinset 3).card := by
  classical
  simp_rw [link_count]
  have htranspose : (∑ v : V, ((G.cliqueFinset 3).filter fun t => v ∈ t).card) =
      ∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, htranspose]
  have hc : (∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card)
      = ∑ _t ∈ G.cliqueFinset 3, 3 := by
    apply Finset.sum_congr rfl
    intro t ht
    have eqf : Finset.univ.filter (fun v => v ∈ t) = t := by ext; simp
    rw [eqf, (mem_cliqueFinset_iff.mp ht).2]
  rw [hc]
  simp [Nat.mul_comm]
  omega
theorem exists_dense_link (hE : ∃ x y, G.Adj x y)
    (hD : Nat.card G.edgeSet ≤ Nat.card (G.cliqueSet 3)) :
    ∃ v, 0 < G.degree v ∧ 3 * G.degree v ≤
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card := by
  classical
  have hcount : G.edgeFinset.card ≤ (G.cliqueFinset 3).card := by
    rw [← G.coe_edgeFinset, ← G.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) : (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card)
      ≤ 3 * G.degree v := by
    by_cases h : 0 < G.degree v
    · exact (hn v h).le
    · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < G.degree x := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  rw [sum_link_count, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hlt
  omega
end Erdos151.DenseLink
namespace Erdos151.NeighborhoodIncidence
open SimpleGraph
open scoped Classical
variable {V : Type*} (G : SimpleGraph V)
def Lone (x y : V) : Prop := G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
theorem lone_symm {x y : V} : Lone G x y ↔ Lone G y x := by
  constructor <;> rintro ⟨h, hn⟩ <;> refine ⟨h.symm, ?_⟩ <;>
    rintro ⟨z, h₁, h₂⟩ <;> exact hn ⟨z, h₂, h₁⟩
theorem unsafe_weight (S : Finset V) (x : V)
    (hx : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 ≤ (S.filter (G.Adj x)).card + (S.filter (Lone G x)).card := by
  by_cases h : ∃ a ∈ S, Lone G x a
  · obtain ⟨a, ha, hl⟩ := h
    have h₁ : 0 < (S.filter (G.Adj x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl.1⟩⟩
    have h₂ : 0 < (S.filter (Lone G x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl⟩⟩
    omega
  · by_contra! hlt
    apply hx
    constructor
    · intro a ha b hb hab _
      have hc : (S.filter (G.Adj x)).card ≤ 1 := by omega
      exact hab (Finset.card_le_one_iff.mp hc (Finset.mem_filter.mpr ha) (Finset.mem_filter.mpr hb))
    · intro a ha hadj
      by_contra hnone
      exact h ⟨a, ha, hadj, hnone⟩
private theorem transpose_card {A B : Type*} (X : Finset A) (S : Finset B) (r : A → B → Prop) :
    (∑ x ∈ X, (S.filter (r x)).card) = ∑ u ∈ S, (X.filter fun x => r x u).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm
theorem bad_incidence_bound (S X B : Finset V) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 * B.card ≤ (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      ∑ u ∈ S, (X.filter (Lone G u)).card := by
  calc
    2 * B.card = ∑ _x ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum fun x hx => unsafe_weight G S x (hbad x hx)
    _ ≤ ∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [Finset.sum_add_distrib, transpose_card X S G.Adj, transpose_card X S (Lone G)]
      congr 1
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun x _ => G.adj_comm x u
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun _ _ => lone_symm G
theorem local_capacity [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v u : V) (S X : Finset V) (huv : G.Adj u v) (hvS : v ∉ S) (hvX : v ∉ X)
    (hSX : Disjoint S X) :
    (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
    (X.filter (Lone G u)).card + C.degree u ≤ G.degree u := by
  classical
  let A := X.filter (G.Adj u)
  let B := S.filter (C.Adj u)
  have dAB : Disjoint A B := hSX.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hvAB : v ∉ A ∪ B := by
    intro hv
    rcases Finset.mem_union.mp hv with ha | hb
    · exact hvX (Finset.mem_filter.mp ha).1
    · exact hvS (Finset.mem_filter.mp hb).1
  have hsub : insert v (A ∪ B) ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact huv
    · rcases Finset.mem_union.mp ha with ha | hb
      · exact (Finset.mem_filter.mp ha).2
      · exact hCG (Finset.mem_filter.mp hb).2
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint dAB] at hcount
  refine ⟨hcount, ?_⟩
  let L := X.filter (Lone G u)
  have dLC : Disjoint L (C.neighborFinset u) := by
    apply Finset.disjoint_left.mpr
    intro a ha hca
    obtain ⟨z, hzu, hza⟩ := htri ((C.mem_neighborFinset u a).mp hca)
    exact (Finset.mem_filter.mp ha).2.2 ⟨z, hCG hzu, hCG hza⟩
  have hLC : L ∪ C.neighborFinset u ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_union.mp ha with hl | hc
    · exact (Finset.mem_filter.mp hl).2.1
    · exact hCG ((C.mem_neighborFinset u a).mp hc)
  have hlcount := Finset.card_le_card hLC
  rw [Finset.card_union_of_disjoint dLC] at hlcount
  exact hlcount
theorem internal_count [Fintype V] (S : Finset V) :
    (∑ u ∈ S, (S.filter (G.Adj u)).card) = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have hl (u : S) :
      (G.induce (S : Set V)).degree u = (S.filter (G.Adj (u : V))).card := by
    change ((G.induce (S : Set V)).neighborFinset u).card = _
    apply Finset.card_bij (fun (x : S) _ => (x : V))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.property, ((G.induce (S : Set V)).mem_neighborFinset u x).mp hx⟩
    · intros; apply Subtype.ext; assumption
    · intro x hx
      obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hux, rfl⟩
  have h := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hl] at h
  rw [← Finset.sum_attach S (fun u => (S.filter (G.Adj u)).card)]
  simpa using h
theorem many_good_outsiders [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v : V) (S X B : Finset V) (hS : ∀ u ∈ S, G.Adj u v)
    (hvS : v ∉ S) (hvX : v ∉ X) (hSX : Disjoint S X) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a))
    (hdeg : ∀ u ∈ S, 8 ≤ C.degree u ∧ G.degree u ≤ 9)
    (hdensity : 3 * S.card ≤ ∑ u ∈ S, (S.filter (C.Adj u)).card)
    (horder : 37 ≤ X.card + S.card + 1) (hsize : S.card = 8 ∨ S.card = 9) :
    (S.card = 8 ∧ 4 ≤ (X \ B).card) ∨ (S.card = 9 ∧ 1 ≤ (X \ B).card) := by
  classical
  have hcap (u : V) (hu : u ∈ S) :=
    local_capacity G C hCG htri v u S X (hS u hu) hvS hvX hSX
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) ≤ 8 * S.card := by
    calc
      _ = ∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card) :=
        Finset.sum_add_distrib.symm
      _ ≤ ∑ _u ∈ S, 8 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).1
        have := (hdeg u hu).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hlone : (∑ u ∈ S, (X.filter (Lone G u)).card) ≤ S.card := by
    calc
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).2
        obtain ⟨_, _⟩ := hdeg u hu
        omega
      _ = _ := by simp
  have hbadcount := bad_incidence_bound G S X B hBX hbad
  have heven := internal_count C S
  rw [Finset.card_sdiff_of_subset hBX]
  rcases hsize with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩
end Erdos151.NeighborhoodIncidence
namespace Erdos151.WeightedNeighborhood
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] (C : SimpleGraph V)
theorem sum_neighbor_degrees :
    (∑ v, ∑ u ∈ C.neighborFinset v, C.degree u) = ∑ v, C.degree v * C.degree v := by
  classical
  have hN (v : V) : C.neighborFinset v = Finset.univ.filter (C.Adj v) := by ext; simp
  calc
    _ = ∑ u, ∑ v : V, if C.Adj v u then C.degree u else 0 := by
      simp_rw [hN, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ v : V, if C.Adj u v then C.degree u else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [C.adj_comm v u]
        _ = ∑ _v ∈ C.neighborFinset u, C.degree u := by rw [hN, Finset.sum_filter]
        _ = _ := by simp
theorem exists_weighted_link (hE : ∃ x y, C.Adj x y)
    (hD : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3)) :
    ∃ v, 0 < C.degree v ∧ 3 * C.degree v + C.degree v * C.degree v ≤
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        ∑ u ∈ C.neighborFinset v, C.degree u := by
  classical
  have hcount : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    rw [← C.coe_edgeFinset, ← C.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, C.degree u) ≤ 3 * C.degree v + C.degree v * C.degree v := by
    by_cases hv : 0 < C.degree v
    · exact (hn v hv).le
    · have he : C.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hv)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < C.degree x := Finset.card_pos.mpr ⟨y, (C.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  simp only [Finset.sum_add_distrib, DenseLink.sum_link_count, sum_neighbor_degrees,
    ← Finset.mul_sum, C.sum_degrees_eq_twice_card_edges] at hlt
  omega
variable (G : SimpleGraph V)
theorem safe_outsider_bound_on_core (D : ℕ) (hmax : ∀ u, 0 < C.degree u → G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 := by
  classical
  obtain ⟨v, hv, hvdense⟩ := exists_weighted_link C hedge hdensity
  let S := C.neighborFinset v
  let X := (insert v S)ᶜ
  let safe (x : V) := G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
    ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a
  let B := X.filter fun x => ¬ safe x
  let A := X \ B
  have hvS : v ∉ S := C.notMem_neighborFinset_self v
  have hvX : v ∉ X := by simp [X]
  have hSX : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    exact fun u hu hx => (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem hu)
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hbad := NeighborhoodIncidence.bad_incidence_bound G S B B (fun _ h => h)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, (A.filter (G.Adj u)).card) =
      ∑ u ∈ S, (X.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hdis : Disjoint (B.filter (G.Adj u)) (A.filter (G.Adj u)) :=
      Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq : B ∪ A = X := Finset.union_sdiff_of_subset hBX
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union, heq]
  have hmono : (∑ u ∈ S, (B.filter (NeighborhoodIncidence.Lone G u)).card) ≤
      ∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card :=
    Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hBX)
  have hcap (u : V) (hu : u ∈ S) :=
    NeighborhoodIncidence.local_capacity G C hCG htri v u S X
      (hCG ((C.mem_neighborFinset v u).mp hu).symm) hvS hvX hSX
  have degree (u : V) (hu : u ∈ S) := hmax u
    ((C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩)
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).1.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  have hlone : (∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card) +
      (∑ u ∈ S, C.degree u) ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).2.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  refine ⟨v, A, hv, Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxB (Finset.mem_filter.mpr ⟨hxX, h⟩)
  · have hA : A.card = X.card - B.card := Finset.card_sdiff_of_subset hBX
    have hcardB := Finset.card_le_card hBX
    have hX : X.card + (S.card + 1) = Fintype.card V := by
      change (insert v S)ᶜ.card + (S.card + 1) = _
      rw [← Finset.card_insert_of_notMem hvS, Finset.card_compl_add_card]
    change 3 * S.card + S.card * S.card ≤
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + ∑ u ∈ S, C.degree u at hvdense
    change 2 * Fintype.card V + S.card * S.card + 2 * S.card +
      (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤
      2 * A.card + 2 * (D * S.card) + 2
    omega
theorem safe_outsider_bound (D : ℕ) (hmax : ∀ u, G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 :=
  safe_outsider_bound_on_core C G D (fun u _ => hmax u) hCG hedge hdensity htri
theorem exists_nine_of_degree_eight (horder : 26 ≤ Fintype.card V)
    (hmax : ∀ u, G.degree u ≤ 8) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hmin : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (T : Finset V), Disjoint (C.neighborFinset v) T ∧
      G.IsIndepSet (T : Set V) ∧
      (∀ x ∈ T, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      9 ≤ (C.neighborFinset v).card + T.card := by
  classical
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    safe_outsider_bound C G 8 hmax hCG hedge hdensity htri
  have hdeg := le_antisymm ((SimpleGraph.degree_le_of_le (v := v) hCG).trans (hmax v)) (hmin v hv)
  rw [hdeg] at hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsub : ({x} : Finset V) ⊆ A := Finset.singleton_subset_iff.mpr hx
  refine ⟨v, {x}, ?_, ?_, fun z hz => hsafe z (hsub hz), ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hzx
    exact (Finset.mem_compl.mp (hout (hsub hzx))) (Finset.mem_insert_of_mem hz)
  · rw [← SimpleGraph.isClique_compl, Finset.coe_singleton]
    exact SimpleGraph.isClique_singleton x
  · rw [C.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton]
end Erdos151.WeightedNeighborhood
namespace Erdos151Research
open SimpleGraph CoreDensity Erdos151.NeighborhoodExtension
open scoped Classical
theorem bound_of_large_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (large : Erdos151.H n ≤ G.degree v) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  calc
    G.cliqueTransversalNumber ≤ ((G.neighborFinset v)ᶜ).card :=
      csInf_le' ⟨_,neighborhood_compl_transversal v,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left large n
theorem bound_at_most_eight {n : ℕ} (hk : Erdos151.H n ≤ 8)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases arrow : Arrow G
  · obtain ⟨C,hCG,hmin⟩ := exists_minimal_core G arrow
    obtain ⟨v,w,adj⟩ := exists_edge_of_arrow hmin.1
    have d := minimal_core_degree C (CliqueFree.anti hCG hK) hmin adj
    exact bound_of_large_degree G v (hk.trans (d.trans (C.degree_le_of_le hCG)))
  · obtain ⟨c,hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
    exact bound_of_good_coloring n G c hc
theorem bound_of_core_extension {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (v : Fin n) (T : Finset (Fin n)) (disj : Disjoint (C.neighborFinset v) T)
    (ind : G.IsIndepSet (T : Set (Fin n)))
    (safe : ∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x)
    (size : Erdos151.H n ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hcore : G.IsCliqueTransversal (C.neighborFinset v)ᶜ := by
    intro Q hQ
    obtain ⟨a,ha,hout⟩ := neighborhood_compl_transversal (G := G) v Q hQ
    refine ⟨a,ha,Finset.mem_compl.mpr (fun hin => (Finset.mem_compl.mp hout) ?_)⟩
    exact (G.mem_neighborFinset v a).mpr (hCG ((C.mem_neighborFinset v a).mp hin))
  have transv := safe_independent_union hcore ind safe
  calc
    G.cliqueTransversalNumber ≤ ((C.neighborFinset v ∪ T)ᶜ).card := csInf_le' ⟨_,transv,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint disj]
      exact Nat.sub_le_sub_left size n
theorem bound_of_core_case {n k : ℕ} (hk : Erdos151.H n ≤ k)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4)
    (core_case : (∀ v, G.degree v < k) → ∀ C : SimpleGraph (Fin n), C ≤ G →
      (∃ x y, C.Adj x y) → Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
      (∀ u, 0 < C.degree u → 8 ≤ C.degree u) →
      (∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) →
      ∃ (v : Fin n) (T : Finset (Fin n)), Disjoint (C.neighborFinset v) T ∧
        G.IsIndepSet (T : Set _) ∧ (∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x) ∧
        k ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases small : ∀ v, G.degree v < k
  · by_cases arrow : Arrow G
    · obtain ⟨C, hCG, hmin⟩ := exists_minimal_core G arrow
      have degree (u : Fin n) (hu : 0 < C.degree u) : 8 ≤ C.degree u := by
        obtain ⟨a, hca⟩ := (C.degree_pos_iff_exists_adj u).mp hu
        exact minimal_core_degree C (CliqueFree.anti hCG hK) hmin hca
      obtain ⟨v,T,disj,ind,safe,size⟩ := core_case small C hCG (exists_edge_of_arrow hmin.1)
        (minimal_core_density C hmin) degree (core_edge_has_common_neighbor hmin)
      exact bound_of_core_extension G C hCG v T disj ind safe (hk.trans size)
    · obtain ⟨c,hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
      exact bound_of_good_coloring n G c hc
  · push Not at small
    obtain ⟨v,hv⟩ := small
    exact bound_of_large_degree G v (hk.trans hv)
theorem bound_at_most_nine {n : ℕ} (hn : 26 ≤ n) (hk : Erdos151.H n ≤ 9)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_core_case hk G hK
  intro small C hCG hedge hdensity hmin htri
  exact Erdos151.WeightedNeighborhood.exists_nine_of_degree_eight C G (by simpa using hn)
    (fun u => Nat.le_of_lt_succ (small u)) hCG hedge hdensity hmin htri
end Erdos151Research
namespace Erdos151Research.RamseyCertificate
def bounded {V : Type*} (adj : V → V → Bool) : ℕ → ℕ → List V → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, a :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun b => !adj a b)
      | _, _ => false
theorem bounded_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset V} {ys : List V} (incl : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length := by
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons a tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k+1) tail = true ∧
            bounded adj fuel k (tail.filter fun b => !adj a b) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases ha : a ∈ s
        · have hsmall : (s.erase a).card ≤ k := by
            apply ih k _ (s.erase a) both.2
            · intro x hx
              obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
              apply List.mem_filter.mpr
              exact ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by simp [ind a ha x hs hxa.symm]⟩
            · intro x hx y hy hxy
              exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          have := Finset.card_erase_add_one ha
          omega
        · apply ih (k+1) tail s both.1 _ ind
          intro x hx
          exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))
end Erdos151Research.RamseyCertificate
namespace Erdos151Research.SmallThresholds
open SimpleGraph RamseyCertificate
theorem upper_of_cyclic {m cap : ℕ} [NeZero m] (p : Fin m → Bool)
    (flip : ∀ x, p (-x) = p x) (zero : p 0 = false)
    (tri : ∀ x y, p x = true → p y = true → p (x-y) = false)
    (checked : bounded (fun a b => p (a-b)) m cap (List.finRange m) = true)
    {n : ℕ} (hn : n ≤ m) : Erdos151.H n ≤ cap := by
  let e := Fin.castLEEmb hn
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => p (e a - e b) = true
      symm := ⟨by intro a b h; rwa [← neg_sub (e a) (e b), flip]⟩
      loopless := ⟨by intro a; simp [zero]⟩ }
  have free : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,-⟩ := is3Clique_iff.mp ht
    have contradiction := tri (e a-e c) (e a-e b) ac ab
    have cancel : (e a-e c)-(e a-e b) = e b-e c := by abel
    rw [cancel] at contradiction
    exact Bool.noConfusion (contradiction.symm.trans bc)
  obtain ⟨s,hs⟩ := Erdos151Research.ThresholdNine.independent_at_threshold n L free
  have bound : (s.map e).card ≤ cap := by
    apply bounded_sound _ m cap (List.finRange m) _ checked
    · intro x _; exact List.mem_finRange x
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg e he)))
  simpa only [Finset.card_map, hs.card_eq] using bound
private def p25 (x : Fin 25) := [1,3,8,17,22,24].contains x.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem at_most_eight {n : ℕ} (hn : n ≤ 25) : Erdos151.H n ≤ 8 := by
  exact upper_of_cyclic p25 (by decide) (by decide) (by decide) (by decide +kernel) hn
end Erdos151Research.SmallThresholds
namespace Erdos151Research.ThresholdTen
open SimpleGraph
open scoped Classical
private theorem nonadjacent_pair {n : ℕ} (G : SimpleGraph (Fin n))
    (hK : G.CliqueFree 4) (A : Finset (Fin n)) (hA : 4 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! h
  obtain ⟨Q, hQA, hQcard⟩ := Finset.exists_subset_card_eq hA
  exact hK Q ⟨fun x hx y hy hxy => h x (hQA hx) y (hQA hy) hxy, hQcard⟩
theorem bound_at_most_ten_of_order_ge_37 {n : ℕ} (hn : 37 ≤ n)
    (hk : Erdos151.H n ≤ 10) (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  apply Erdos151Research.bound_of_core_case hk G hK
  intro small C hCG hedge hdensity hmin htri
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    Erdos151.WeightedNeighborhood.safe_outsider_bound C G 9
      (fun u => Nat.le_of_lt_succ (small u)) hCG hedge hdensity htri
  have hdegreeMin := hmin v hv
  have hdegreeMax : C.degree v ≤ 9 :=
    (C.degree_le_of_le (v := v) hCG).trans (Nat.le_of_lt_succ (small v))
  rw [Fintype.card_fin] at hcount
  have finish (T : Finset (Fin n)) (hTA : T ⊆ A) (hind : G.IsIndepSet (T : Set (Fin n)))
      (hsize : 10 ≤ C.degree v + T.card) :
      Disjoint (C.neighborFinset v) T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
      (∀ x ∈ T, Erdos151.NeighborhoodExtension.SafeToAdd (G := G) (C.neighborFinset v) x) ∧
      10 ≤ (C.neighborFinset v).card + T.card := by
    refine ⟨Finset.disjoint_left.mpr ?_, hind, fun x hx => hsafe x (hTA hx), ?_⟩
    · intro x hx hxT
      let _ : DecidableEq (Fin n) := Classical.decEq _
      exact (Finset.mem_compl.mp (hout (hTA hxT))) (Finset.mem_insert_of_mem hx)
    · simpa only [C.card_neighborFinset_eq_degree] using hsize
  have hdegree : C.degree v = 8 ∨ C.degree v = 9 := by omega
  rcases hdegree with hd | hd
  · rw [hd] at hcount
    obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := nonadjacent_pair G hK A (by omega)
    refine ⟨v, {x, y}, finish {x, y} ?_ ?_ ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    · rw [← SimpleGraph.isClique_compl, Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => ⟨hxy, hnxy⟩
    · rw [hd, Finset.card_pair hxy]
  · rw [hd] at hcount
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine ⟨v, {x}, finish {x} (Finset.singleton_subset_iff.mpr hx) ?_ ?_⟩
    · rw [← SimpleGraph.isClique_compl, Finset.coe_singleton]
      exact SimpleGraph.isClique_singleton x
    · rw [hd, Finset.card_singleton]
private def step36 (x : Fin 36) : Bool := [1, 3, 8, 13, 18, 23, 28, 33, 35].contains x.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem at_most_nine_of_order_le_36 {n : ℕ} (hn : n ≤ 36) : Erdos151.H n ≤ 9 := by
  exact Erdos151Research.SmallThresholds.upper_of_cyclic step36
    (by decide) (by decide) (by decide) (by decide +kernel) hn
theorem cliqueFree_four_threshold_ten (n : ℕ) (hk : Erdos151.H n = 10)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hn : 37 ≤ n := by
    by_contra! h
    have := at_most_nine_of_order_le_36 (n := n) (by omega)
    omega
  exact bound_at_most_ten_of_order_ge_37 hn hk.le G hK
end Erdos151Research.ThresholdTen
namespace Erdos151Research
private abbrev IsGraphRamsey (n r s : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree r ∧ (Gᶜ).CliqueFree s)
end Erdos151Research
open SimpleGraph
namespace Erdos151Research.RamseyThreeFour
lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hGc⟩
  have low_degree (H : SimpleGraph (Fin 6)) (h : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
      H.degree 0 < 3 := by
    by_contra! hdeg
    apply hc.mono hdeg (H.neighborFinset 0)
    refine ⟨?_, rfl⟩
    rw [H.coe_neighborFinset, H.isClique_compl]
    exact H.isIndepSet_neighborSet_of_triangleFree h 0
  have hd := low_degree G hG hGc
  have hdc := low_degree Gᶜ hGc (by simpa using hG)
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega
lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hGc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have upper : G.degree v < 4 := by
      by_contra! h
      apply hGc.mono h (G.neighborFinset v)
      refine ⟨?_, rfl⟩
      rw [G.coe_neighborFinset, G.isClique_compl]
      exact G.isIndepSet_neighborSet_of_triangleFree hG v
    have comp_upper : Gᶜ.degree v < 6 := by
      by_contra! h
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 6) (s := Gᶜ.neighborFinset v) (by simpa using h)
      have hv (i : Fin 6) : Gᶜ.Adj v (f i) :=
        (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
      let H := G.comap f
      let e : H ↪g G := SimpleGraph.Embedding.comap f G
      let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
      apply six_works H
      refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
      intro t ht
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
      have htri : Gᶜ.IsNClique 3 {f a, f b, f c} := is3Clique_triple_iff.mpr
        ⟨ec.map_adj_iff.mpr hab, ec.map_adj_iff.mpr hac, ec.map_adj_iff.mpr hbc⟩
      apply hGc _ (htri.insert (a := v) ?_)
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hv a
      · exact hv b
      · exact hv c
    rw [G.degree_compl, Fintype.card_fin] at comp_upper
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega
end Erdos151Research.RamseyThreeFour
namespace Erdos151Research.ThresholdEleven
open SimpleGraph
private def exooNeighbors : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540,
  10449924002822, 2336533725960, 24192494355458, 45093264424970,
  4975753728032, 17592465502241, 35193129861209, 3588722130952,
  2406256493336, 13489569792512, 1409026101349, 8796519137544,
  9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002,
  35880727257152, 18764796003590, 9346691629088, 2886226453632,
  85966572176, 23125265743874, 4832047173, 35356177082692,
  4433520101520, 34383072644, 2336745464072, 2214593249288,
  13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265,
  9758737433152, 2476074075264 ]
private def exooAdj (a b : Fin 46) : Bool := (exooNeighbors[a.val]!).testBit b.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem exoo_symm : ∀ a b : Fin 46, exooAdj a b = exooAdj b a := by
  decide +kernel
private theorem exoo_loopless : ∀ a : Fin 46, exooAdj a a = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem exoo_no_triangle :
    ∀ a b : Fin 46, exooAdj a b = true →
      ∀ c : Fin 46, exooAdj a c = true → exooAdj b c = false := by
  decide +kernel
private def exooTail (i : Fin 46) : List (Fin 46) :=
  (List.finRange 46).filter fun j => decide (i < j) && !exooAdj i j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem exoo_tail_cap (i : Fin 46) :
    RamseyCertificate.bounded exooAdj 46 9 (exooTail i) = true := by
  fin_cases i <;> decide +kernel
private theorem exoo_indep_cap (T : Finset (Fin 46))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → exooAdj a b = false) : T.card ≤ 10 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 9 := by
      apply RamseyCertificate.bounded_sound exooAdj 46 9 (exooTail i) _ (exoo_tail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt, hnj]⟩
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
theorem at_most_ten_of_order_le_46 {n : ℕ} (hn : n ≤ 46) : Erdos151.H n ≤ 10 := by
  let e := Fin.castLEEmb hn
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => exooAdj (e a) (e b) = true
      symm := ⟨by intro a b h; rwa [exoo_symm]⟩
      loopless := ⟨by
        intro a h
        exact Bool.noConfusion ((exoo_loopless (e a)).symm.trans h)⟩ }
  have free : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
    exact Bool.noConfusion ((exoo_no_triangle (e a) (e b) hab (e c) hac).symm.trans hbc)
  obtain ⟨s, hs⟩ := ThresholdNine.independent_at_threshold n L free
  have hbound : (s.map e).card ≤ 10 := by
    apply exoo_indep_cap
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg e he)))
  simpa only [Finset.card_map, hs.card_eq] using hbound
end Erdos151Research.ThresholdEleven
namespace Erdos151Research.ThresholdEleven
open Finset SimpleGraph CoreDensity Erdos151.NeighborhoodExtension
open scoped Classical
variable {n : ℕ}
private theorem transv_of_subset (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hS : G.IsCliqueTransversal Sᶜ) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, hxQ, hx⟩ := hS Q hQ
  exact ⟨x, hxQ, mem_compl.mpr fun ht => (mem_compl.mp hx) (hTS ht)⟩
private theorem independent_transv (G : SimpleGraph (Fin n)) {T : Finset (Fin n)}
    (hT : G.IsIndepSet (T : Set (Fin n))) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, y, hxQ, hyQ, hxy⟩ := one_lt_card_iff.mp hQ.2
  by_contra! h
  have hxT : x ∈ T := notMem_compl.mp (h x hxQ)
  have hyT : y ∈ T := notMem_compl.mp (h y hyQ)
  exact hT hxT hyT hxy (hQ.1.1 hxQ hyQ hxy)
private theorem ramsey_in_finset (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    {k r s : ℕ} (hr : IsGraphRamsey k r s) (hW : k ≤ W.card) :
    (∃ Q ⊆ W, G.IsNClique r Q) ∨ ∃ T ⊆ W, Gᶜ.IsNClique s T := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := W)
    (by simpa using hW)
  let F := G.comap f
  let e : F ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hsubset (T : Finset (Fin k)) : T.map f ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  by_cases hF : F.CliqueFree r
  · right
    have hn : ¬ Fᶜ.CliqueFree s := fun hc => hr F ⟨hF, hc⟩
    unfold CliqueFree at hn
    push Not at hn
    obtain ⟨T, hT⟩ := hn
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact ec.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩
  · left
    unfold CliqueFree at hF
    push Not at hF
    obtain ⟨T, hT⟩ := hF
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact e.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩
private theorem nonadjacent_pair (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (A : Finset (Fin n)) (hA : 4 ≤ A.card) :
    ∃ T ⊆ A, T.card = 2 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  classical
  have hpair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨Q, hQA, hQcard⟩ := exists_subset_card_eq hA
    exact hG Q ⟨fun x hx y hy hxy => h x (hQA hx) y (hQA hy) hxy, hQcard⟩
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := hpair
  refine ⟨{x, y}, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy, ?_⟩
  rw [← SimpleGraph.isClique_compl, coe_pair, SimpleGraph.isClique_pair]
  exact fun _ => ⟨hxy, hn⟩
private theorem independent_triple (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (A : Finset (Fin n)) (hA : 9 ≤ A.card) :
    ∃ T ⊆ A, T.card = 3 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  rcases ramsey_in_finset Gᶜ A RamseyThreeFour.nine_works hA with
    ⟨T, hTA, hT⟩ | ⟨Q, _, hQ⟩
  · exact ⟨T, hTA, hT.card_eq, (SimpleGraph.isClique_compl G).mp hT.isClique⟩
  · exact (hG Q (by simpa using hQ)).elim
private theorem safe_triple_of_six (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, T.card = 3 ∧ G.IsCliqueTransversal Tᶜ := by
  classical
  by_cases large : ∃ v, 3 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, hv⟩ := large
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hv
    have hsub : T ⊆ G.neighborFinset v := fun x hx =>
      (G.mem_neighborFinset v x).mpr (mem_filter.mp (hT hx)).2
    exact ⟨T, hT.trans (filter_subset _ _), hcard,
      transv_of_subset G hsub (neighborhood_compl_transversal v)⟩
  rcases ramsey_in_finset G W RamseyThreeFour.six_works hW with
    ⟨Q, hQW, hQ⟩ | ⟨T, hTW, hT⟩
  swap
  · exact ⟨T, hTW, hT.card_eq, independent_transv G
      ((SimpleGraph.isClique_compl G).mp hT.isClique)⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hQ
  have haW : a ∈ W := hQW (by simp)
  have hbW : b ∈ W := hQW (by simp)
  have hcW : c ∈ W := hQW (by simp)
  have hrest : 0 < (W \ {a, b, c}).card := by
    rw [card_sdiff_of_subset hQW, hQ.card_eq]
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hrest
  have hxW := (mem_sdiff.mp hx).1
  have hxabc : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    simpa using (mem_sdiff.mp hx).2
  have no_third {u v w : Fin n} (hv : v ∈ W) (hw : w ∈ W)
      (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w)
      (hxv : x ≠ v) (hxw : x ≠ w) : ¬ G.Adj u x := by
    intro hux
    have hsub : ({v, w, x} : Finset (Fin n)) ⊆ W.filter (G.Adj u) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨hv, huv⟩, ⟨⟨hw, huw⟩, ⟨hxW, hux⟩⟩⟩
    have hcard : ({v, w, x} : Finset (Fin n)).card = 3 := by
      simp [hvw, hxv.symm, hxw.symm]
    exact large ⟨u, hcard ▸ card_le_card hsub⟩
  have hax := no_third hbW hcW hab hac hbc.ne hxabc.2.1 hxabc.2.2
  have hbx := no_third haW hcW hab.symm hbc hac.ne hxabc.1 hxabc.2.2
  let P : Finset (Fin n) := {a, b}
  have hP : G.IsCliqueTransversal Pᶜ := by
    apply transv_of_subset G (S := G.neighborFinset c) _ (neighborhood_compl_transversal c)
    simpa [P, insert_subset_iff, singleton_subset_iff] using And.intro hac.symm hbc.symm
  have hxind : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hsafe : ∀ y ∈ ({x} : Finset (Fin n)), SafeToAdd (G := G) P y := by
    intro y hy
    have hyx : y = x := mem_singleton.mp hy
    subst y
    have hnone (z : Fin n) (hz : z ∈ P) : ¬ G.Adj x z := by
      rcases (show z = a ∨ z = b by simpa [P] using hz) with rfl | rfl
      · exact fun h => hax h.symm
      · exact fun h => hbx h.symm
    refine ⟨fun z hz _ _ _ _ => hnone z hz.1 hz.2, ?_⟩
    exact fun z hz ha => (hnone z hz ha).elim
  have hTW : insert x P ⊆ W := insert_subset_iff.mpr
    ⟨hxW, insert_subset_iff.mpr ⟨haW, singleton_subset_iff.mpr hbW⟩⟩
  refine ⟨insert x P, hTW, by simp [P, hxabc.1, hxabc.2.1, hab.ne], ?_⟩
  have hu : P ∪ ({x} : Finset (Fin n)) = insert x P := by
    rw [union_comm, singleton_union]
  rw [← hu]
  exact safe_independent_union hP hxind hsafe
private theorem compatible_union (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hs : G.IsCliqueTransversal Sᶜ) (ht : G.IsCliqueTransversal Tᶜ)
    (hsafe : ∀ x ∈ T, SafeToAdd (G := G) S x)
    (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y →
      ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    G.IsCliqueTransversal (S ∪ T)ᶜ := by
  classical
  intro Q hQ
  by_contra! hmiss
  have hQT (z : Fin n) (hz : z ∈ Q) : z ∈ S ∨ z ∈ T :=
    mem_union.mp (notMem_compl.mp (hmiss z hz))
  obtain ⟨a, haQ, haT⟩ := ht Q hQ
  obtain ⟨x, hxQ, hxS⟩ := hs Q hQ
  have haS := (hQT a haQ).resolve_right (mem_compl.mp haT)
  have hxT := (hQT x hxQ).resolve_left (mem_compl.mp hxS)
  have hax : x ≠ a := fun h => (mem_compl.mp hxS) (h ▸ haS)
  have hxa := hQ.1.1 hxQ haQ hax
  have sub : Q ⊆ S ∪ {x} := by
    intro y hy
    rcases hQT y hy with hyS | hyT
    · exact mem_union_left _ hyS
    by_cases hyx : y = x
    · exact mem_union_right _ (mem_singleton.mpr hyx)
    have hya : y ≠ a := fun h => (mem_compl.mp haT) (h ▸ hyT)
    exact (hcompatible x hxT y hyT (hQ.1.1 hxQ hy (fun h => hyx h.symm)) a haS hxa
      (hQ.1.1 hy haQ hya)).elim
  have hind : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hsingle : ∀ y ∈ ({x} : Finset (Fin n)), SafeToAdd (G := G) S y := by
    intro y hy
    simpa only [mem_singleton.mp hy] using hsafe x hxT
  obtain ⟨y, hyQ, hy⟩ := safe_independent_union hs hind hsingle Q hQ
  exact (mem_compl.mp hy) (sub hyQ)
private theorem six_compatible_outsiders (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (S A : Finset (Fin n)) (hA : A.card ≤ 8)
    (hcross : 12 + (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 2 * A.card) :
    ∃ W ⊆ A, 6 ≤ W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
  classical
  let Z := A.filter fun x => ∀ u ∈ S, ¬ G.Adj x u
  let P := A \ Z
  have hZA : Z ⊆ A := filter_subset _ _
  have hPA : P ⊆ A := sdiff_subset
  have hsum : P.card + Z.card = A.card := card_sdiff_add_card_eq_card hZA
  have hPcross : P.card ≤ ∑ u ∈ S, (A.filter (G.Adj u)).card := by
    calc
      P.card = ∑ _x ∈ P, 1 := by simp
      _ ≤ ∑ x ∈ P, (S.filter fun u => G.Adj u x).card := by
        apply sum_le_sum
        intro x hx
        have h := (mem_sdiff.mp hx).2
        simp only [Z, mem_filter, (mem_sdiff.mp hx).1, true_and] at h
        push Not at h
        obtain ⟨u, hu, hxu⟩ := h
        exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu.symm⟩⟩
      _ ≤ ∑ x ∈ A, (S.filter fun u => G.Adj u x).card :=
        sum_le_sum_of_subset_of_nonneg hPA (fun _ _ _ => Nat.zero_le _)
      _ = ∑ u ∈ S, (A.filter (G.Adj u)).card := by
        simp_rw [card_filter]
        exact sum_comm
  have extend : ∃ E ⊆ P, G.IsIndepSet (E : Set (Fin n)) ∧ 6 ≤ Z.card + E.card := by
    by_cases hz : 6 ≤ Z.card
    · exact ⟨∅, empty_subset P, by simp, by simpa using hz⟩
    by_cases hz5 : Z.card = 5
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
      refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp [hz5]⟩
      rw [← SimpleGraph.isClique_compl, coe_singleton]
      exact SimpleGraph.isClique_singleton x
    obtain ⟨E, hEP, hEcard, hEi⟩ := nonadjacent_pair G hG P (by omega)
    exact ⟨E, hEP, hEi, by omega⟩
  obtain ⟨E, hEP, hEi, hsize⟩ := extend
  have hd : Disjoint Z E := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hxE => (mem_sdiff.mp (hEP hxE)).2 hx
  refine ⟨Z ∪ E, union_subset hZA (hEP.trans hPA), by
    simpa only [card_union_of_disjoint hd] using hsize,
    ?_⟩
  intro x hx y hy hxy u hu hxu hyu
  have hxZ : x ∉ Z := fun hxZ => (mem_filter.mp hxZ).2 u hu hxu
  have hyZ : y ∉ Z := fun hyZ => (mem_filter.mp hyZ).2 u hu hyu
  exact hEi ((mem_union.mp hx).resolve_left hxZ) ((mem_union.mp hy).resolve_left hyZ) hxy.ne hxy
private theorem weighted_core_free_set (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hn : 47 ≤ n) (hmax : ∀ u, G.degree u ≤ 10) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hmin : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
  classical
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    Erdos151.WeightedNeighborhood.safe_outsider_bound C G 10 hmax hCG hedge hdensity htri
  let S := C.neighborFinset v
  have hS : G.IsCliqueTransversal Sᶜ := by
    apply transv_of_subset G (S := G.neighborFinset v) _ (neighborhood_compl_transversal v)
    exact fun x hx => (G.mem_neighborFinset v x).mpr (hCG ((C.mem_neighborFinset v x).mp hx))
  have hminv := hmin v hv
  have hmaxv := (C.degree_le_of_le (v := v) hCG).trans (hmax v)
  rw [Fintype.card_fin] at hcount
  have assemble (T : Finset (Fin n)) (hTA : T ⊆ A)
      (ht : G.IsCliqueTransversal Tᶜ)
      (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y →
        ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u)
      (hsize : 11 ≤ C.degree v + T.card) :
      ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
    have hd : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro x hx hxT
      let _ : DecidableEq (Fin n) := Classical.decEq _
      exact (mem_compl.mp (hout (hTA hxT))) (mem_insert_of_mem hx)
    refine ⟨S ∪ T, compatible_union G hS ht (fun x hx => hsafe x (hTA hx)) hcompatible, ?_⟩
    rw [card_union_of_disjoint hd]
    simpa only [S, C.card_neighborFinset_eq_degree] using hsize
  have independent (T : Finset (Fin n)) (hTA : T ⊆ A)
      (hind : G.IsIndepSet (T : Set (Fin n))) (hsize : 11 ≤ C.degree v + T.card) :
      ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
    exact assemble T hTA (independent_transv G hind)
      (fun x hx y hy hxy => (hind hx hy hxy.ne hxy).elim) hsize
  have hd : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 := by omega
  rcases hd with hd | hd | hd
  · rw [hd] at hcount
    by_cases hA : 9 ≤ A.card
    · obtain ⟨T, hTA, hTcard, hTi⟩ := independent_triple G hG A hA
      exact independent T hTA hTi (by omega)
    obtain ⟨W, hWA, hWcard, hcompatible⟩ := six_compatible_outsiders G hG S A
      (by omega) (by dsimp only [S]; omega)
    obtain ⟨T, hTW, hTcard, hT⟩ := safe_triple_of_six G W hWcard
    exact assemble T (hTW.trans hWA) hT
      (fun x hx y hy => hcompatible x (hTW hx) y (hTW hy)) (by omega)
  · rw [hd] at hcount
    obtain ⟨T, hTA, hTcard, hTi⟩ := nonadjacent_pair G hG A (by omega)
    exact independent T hTA hTi (by omega)
  · rw [hd] at hcount
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
    refine independent {x} (singleton_subset_iff.mpr hx) ?_ (by simp [hd])
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
theorem bound_at_most_eleven_of_order_ge_47 (hn : 47 ≤ n) (hk : Erdos151.H n ≤ 11)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases small : ∀ v, G.degree v < 11
  · by_cases arrow : Arrow G
    · obtain ⟨C, hCG, hmin⟩ := exists_minimal_core G arrow
      have degree (u : Fin n) (hu : 0 < C.degree u) : 8 ≤ C.degree u := by
        obtain ⟨a, hca⟩ := (C.degree_pos_iff_exists_adj u).mp hu
        exact minimal_core_degree C (CliqueFree.anti hCG hG) hmin hca
      obtain ⟨U, hU, hsize⟩ := weighted_core_free_set G C hG hn
        (fun u => Nat.le_of_lt_succ (small u)) hCG (exists_edge_of_arrow hmin.1)
        (minimal_core_density C hmin) degree (core_edge_has_common_neighbor hmin)
      calc
        G.cliqueTransversalNumber ≤ Uᶜ.card := csInf_le' ⟨_, hU, rfl⟩
        _ ≤ n - Erdos151.H n := by
          rw [card_compl, Fintype.card_fin]
          exact Nat.sub_le_sub_left (hk.trans hsize) n
    · obtain ⟨c, hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
      exact bound_of_good_coloring n G c hc
  · push Not at small
    obtain ⟨v, hv⟩ := small
    exact Erdos151Research.bound_of_large_degree G v (hk.trans hv)
theorem cliqueFree_four_threshold_eleven (n : ℕ) (hk : Erdos151.H n = 11)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hn : 47 ≤ n := by
    by_contra! h
    have := at_most_ten_of_order_le_46 (n := n) (by omega)
    omega
  exact bound_at_most_eleven_of_order_ge_47 hn hk.le G hG
end Erdos151Research.ThresholdEleven
end Part9to11

namespace PartR53
namespace Ramsey151Witness
private def rows : Array Nat :=
#[44017215603840,90164472848640,4400659583488,290293904098304,582788038264832,1161177761715200,2322356060299264,145510543392769,612571054082,400508388356,148030347018793,2328164340858896,152729039667236,6409199550530,1128889273417740,658951196639496,51267212673536,384004989665312,767460223486272,1254544981889544,2509227402731776,2854343191581186,3141304720557190,1990667412703237,2990783296831502,3729685175607317,2815033772425251,1407941820317783,1214995247464588,175990923985232,2322306005476024,141012368949621,1649302045418,291370667345360,582741296950184,285873308455761,290271623441056,580543247899712,1161086493702784,2322172995532032,140750646585344,17189688338,34362600580,1125977221959689,2251954710282258,275439747105,551133284418,1408477097628800,140849337991176,154717683728,149808904421408,18143140382784]
private def edge (a b : Nat) : Bool := (rows.getD a 0).testBit b
private def matrixOK : Bool :=
  (List.range 52).all fun a =>
    !(edge a a) && (List.range 52).all fun b => edge a b == edge b a
private def triangleOK : Bool :=
  (List.range 52).all fun a =>
    (List.range 52).all fun b =>
      !(edge a b) || ((rows.getD a 0 &&& rows.getD b 0) == 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem matrix_checked : matrixOK = true := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem triangle_checked : triangleOK = true := by rfl
private inductive Tree where
  | leaf (matching : List (Nat × Nat))
  | branch (vertex : Nat) (take skip : Tree)
private def pr : Nat → Nat → List (Nat × Nat)
  | k+1, c => (c % 64, c / 64 % 64) :: pr k (c / 4096)
  | 0, _ => []
private def dec : Nat → Nat → Tree × Nat
  | n+1, c =>
    if c % 64 = 0 then (.leaf (pr (c / 64 % 64) (c / 4096)), c / 4096 / 4096 ^ (c / 64 % 64))
    else match dec n (c / 64) with
      | (a, r) => match dec n r with
        | (b, r) => (.branch (c % 64 - 1) a b, r)
  | 0, c => (.leaf [], c)
private def kept (v : Nat) (pool : List Nat) : List Nat :=
  (pool.erase v).filter fun w => !(edge v w)
private def pairOK (a b : Nat) (pool : List Nat) (need : Nat) : Bool :=
  (pool.contains a && pool.contains b) && (edge a b && decide (0 < need))
private def matchOK : List (Nat × Nat) → List Nat → Nat → Bool
  | [], pool, need => decide (pool.length < need)
  | (a, b) :: rest, pool, need =>
      pairOK a b pool need && matchOK rest ((pool.erase a).erase b) (need - 1)
private def pivotOK (v : Nat) (pool : List Nat) (need : Nat) : Bool :=
  pool.contains v && decide (0 < need)
private def treeOK : Tree → List Nat → Nat → Bool
  | .leaf matching, pool, need => matchOK matching pool need
  | .branch v take skip, pool, need =>
      pivotOK v pool need &&
        (treeOK take (kept v pool) (need - 1) && treeOK skip (pool.erase v) need)
private theorem joinChecks (v : Nat) (take skip : Tree) (pool : List Nat) (need : Nat)
    (hv : pivotOK v pool need = true)
    (ht : treeOK take (kept v pool) (need - 1) = true)
    (hs : treeOK skip (pool.erase v) need = true) :
    treeOK (.branch v take skip) pool need = true := by
  rw [treeOK, hv, ht, hs] <;> rfl
private def treeRootTTTT : Tree := (dec 2 0xc99b547519cc8c9847180).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTT : treeOK treeRootTTTT ([7, 9, 12, 17, 20, 25, 29, 33, 35, 39, 45, 49, 50]) 8 = true := by rfl
private def treeRootTTTST : Tree := (dec 2 0xc99b54007846751409180).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTST : treeOK treeRootTTTST ([0, 6, 7, 9, 16, 17, 20, 25, 29, 33, 45, 49, 50]) 8 = true := by rfl
private def treeRootTTTSS : Tree := (dec 6 0x274098c26721517611c60326422509c5444007c8545d1a19d02421400490990109c6851145030c99bc78468c9100caf1e11a30c00ee).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTSS : treeOK treeRootTTTSS ([0, 2, 5, 6, 7, 9, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by rfl
private def treeRootTTTS : Tree := .branch 12 treeRootTTTST treeRootTTTSS
private theorem checkedRootTTTS : treeOK treeRootTTTS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by
  exact joinChecks 12 treeRootTTTST treeRootTTTSS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9
    (by rfl) checkedRootTTTST checkedRootTTTSS
private def treeRootTTT : Tree := .branch 31 treeRootTTTT treeRootTTTS
private theorem checkedRootTTT : treeOK treeRootTTT ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 31, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by
  exact joinChecks 31 treeRootTTTT treeRootTTTS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 31, 33, 35, 39, 45, 47, 49, 50]) 9
    (by rfl) checkedRootTTTT checkedRootTTTS
private def treeRootTTSTT : Tree := (dec 2 0xb4546b3a7019c4f846180).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSTT : treeOK treeRootTTSTT ([0, 5, 6, 14, 15, 17, 25, 28, 33, 39, 43, 45, 49]) 8 = true := by rfl
private def treeRootTTSTS : Tree := (dec 4 0x9d07231a1ad115e099b53c4f20041c785b53c4f8461403e741c08e4457b13e1186001).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSTS : treeOK treeRootTTSTS ([0, 2, 5, 6, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9 = true := by rfl
private def treeRootTTST : Tree := .branch 9 treeRootTTSTT treeRootTTSTS
private theorem checkedRootTTST : treeOK treeRootTTST ([0, 2, 5, 6, 9, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9 = true := by
  exact joinChecks 9 treeRootTTSTT treeRootTTSTS ([0, 2, 5, 6, 9, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9
    (by rfl) checkedRootTTSTT checkedRootTTSTS
private def treeRootTTSST : Tree := (dec 8 0xc2145d4cc9d0c4f140c114cc9d0c4f1001cc4f04713e118401dc2119d710c4f4cc1403dd732391c211b13e730600ac2119d710253c4f9ce1801b08517724e74313c50324f04674313c4007c2119d9d0c4f100183).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSST : treeOK treeRootTTSST ([2, 5, 6, 9, 12, 14, 15, 16, 17, 19, 20, 28, 29, 30, 33, 39, 48, 49, 50]) 9 = true := by rfl
private def treeRootTTSSS : Tree := (dec 10 0x1f19d7077b066d5313eb3092a738900676d5313e730a25e1c60331dcc99b54c4f24a9cc7c61c049d7113b266d5313e731e24702244e9ca84675c1dec19ad4c4f20052d51d46b84a9d37c77b26713c8024c19c4fc8e4cc787746180c99c4f4cc7871004b24dd4713de1c40248ce45d313c99c4f140891c2345dc93c4f9ca787180c93c11c4f9ca7871401f13e729e1e318402e19db53c4f9ca787140b324e742d51d4713c50220f08c676742b5313d908603066b4313dd18400f8ce0999d0c4f1008ab5313e739d1a11c500aad4c4f9ce4c9846140746).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSSS : treeOK treeRootTTSSS ([2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10 = true := by rfl
private def treeRootTTSS : Tree := .branch 0 treeRootTTSST treeRootTTSSS
private theorem checkedRootTTSS : treeOK treeRootTTSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10 = true := by
  exact joinChecks 0 treeRootTTSST treeRootTTSSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10
    (by rfl) checkedRootTTSST checkedRootTTSSS
private def treeRootTTS : Tree := .branch 47 treeRootTTST treeRootTTSS
private theorem checkedRootTTS : treeOK treeRootTTS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10 = true := by
  exact joinChecks 47 treeRootTTST treeRootTTSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10
    (by rfl) checkedRootTTST checkedRootTTSS
private def treeRootTT : Tree := .branch 3 treeRootTTT treeRootTTS
private theorem checkedRootTT : treeOK treeRootTT ([0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10 = true := by
  exact joinChecks 3 treeRootTTT treeRootTTS ([0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10
    (by rfl) checkedRootTTT checkedRootTTS
private def treeRootTSTTT : Tree := (dec 2 0x98fa13b5dbf08c62a7c621c0).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTTT : treeOK treeRootTSTTT ([6, 10, 15, 19, 29, 34, 35, 38, 39, 40, 45, 47, 48, 49]) 8 = true := by rfl
private def treeRootTSTTS : Tree := (dec 5 0x221e63f194a167cf08c47684c800a971123c0fa221c502eb53a0f9878852a7c441801e51a31339cf9a216d4c6030).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTTS : treeOK treeRootTSTTS ([4, 5, 6, 7, 10, 15, 19, 29, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9 = true := by rfl
private def treeRootTSTT : Tree := .branch 30 treeRootTSTTT treeRootTSTTS
private theorem checkedRootTSTT : treeOK treeRootTSTT ([4, 5, 6, 7, 10, 15, 19, 29, 30, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9 = true := by
  exact joinChecks 30 treeRootTSTTT treeRootTSTTS ([4, 5, 6, 7, 10, 15, 19, 29, 30, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9
    (by rfl) checkedRootTSTTT checkedRootTSTTS
private def treeRootTSTST : Tree := (dec 5 0xb667d3a1c746c62c19a8a9ce200b537c675cc199ca14042a4ed9b18a738402d4e7382010c2fa1f4ed7663ca9f1886024).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTST : treeOK treeRootTSTST ([6, 10, 14, 15, 19, 25, 28, 29, 31, 34, 35, 38, 39, 40, 42, 45, 47, 48, 49]) 9 = true := by rfl
private def treeRootTSTSS : Tree := (dec 13 0x2d9898a87305f31a53860287305f31a53a6245006989885c2fa1c946140a331a53a75f0bed162246010b66262a1c9ce100a1c9ce9890c01a73ad1622430106b31a53a75f0be63e2159107014a93266a1cc199cecc6b451c0cb36705e73a51b110fa1326d1480086709d794ea8fa1c8891806709d794ea0f100219c2a1dca2738403282625f162c653a7cd9c07a93a0800e959c1325f1621c50107ad4e63e87078b05f319910702d99c1f0673184032a0fc627075f06731408284df98fc621d9c0501e2e84df98fc6d7579f36652a21c80199577713e84e61c50069719d73e6885b53140c24).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTSS : treeOK treeRootTSTSS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by rfl
private def treeRootTSTS : Tree := .branch 30 treeRootTSTST treeRootTSTSS
private theorem checkedRootTSTS : treeOK treeRootTSTS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by
  exact joinChecks 30 treeRootTSTST treeRootTSTSS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10
    (by rfl) checkedRootTSTST checkedRootTSTSS
private def treeRootTST : Tree := .branch 2 treeRootTSTT treeRootTSTS
private theorem checkedRootTST : treeOK treeRootTST ([2, 4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by
  exact joinChecks 2 treeRootTSTT treeRootTSTS ([2, 4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10
    (by rfl) checkedRootTSTT checkedRootTSTS
private def treeRootTSSTT : Tree := (dec 4 0xce75f19468443ea445b400dc200a9116d5e70dc8461406a11b3644c5700faad14600f).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSTT : treeOK treeRootTSSTT ([0, 3, 4, 5, 6, 14, 15, 17, 23, 25, 28, 33, 37, 39, 42, 45, 49, 51]) 9 = true := by rfl
private def treeRootTSSTS : Tree := (dec 13 0x339e43e646111c0a30060211237243e644401890f9918448c05c214045c097027cd09448663c600690f9911629d07025c01801e74251a64459211230170870049911641a19d04c37028c01c0cb39d709c8c48469643c38870339c685c083032ba43e64458b15e741c8c686d4c80179d0b664459068450046b39d702d9869611318859037080275f188590372118501aaf18a64674211a30190860318a646119900401d9d08468c064210084664008075090fc628468dc099140bad9b188066118402b7f15e215ecd900f98685c42a4c80263ea4f31a21570050051a1644797a8fc62140b8f).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSTS : treeOK treeRootTSSTS ([0, 2, 3, 4, 5, 6, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10 = true := by rfl
private def treeRootTSST : Tree := .branch 9 treeRootTSSTT treeRootTSSTS
private theorem checkedRootTSST : treeOK treeRootTSST ([0, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10 = true := by
  exact joinChecks 9 treeRootTSSTT treeRootTSSTS ([0, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10
    (by rfl) checkedRootTSSTT checkedRootTSSTS
private def treeRootTSSST : Tree := (dec 14 0x339d49688714b00ea0860339d4970871484014c21cd4a13c52100a21cd4c520c0111c034e8ce7525a82140c034e8cd40c0445c2111dcd4a13c52a901803f39d49688714b00c5021a3353148300fce7525c030c0cd40403c52b3527425389083c13a1d131488008ce75257441c0100cd47441c00c04739d49420335010118b084477350700400fcd494ec2111d1c0140290c034e89d0c443821c0180c033a7c440c0af00ce9f110700400a9d03822531c0100407ce752598fa93844140cd498fa938441003f39d496a3e110403352a3e110300f2899b0873527384032a932669cec441009ce4c908040776a4e83e62507335253a11070335094283e538400898fa13250707100989040ac7a87989425533192844180118a879894275f17468683831c05dd1a11e69ce1005099b15e73a118401d7468477102539ce14041aa211e6cd4c529d04c3180ce7a211e64c31009a88479a74130c401a1e6cd46529504c31406339d49611c30335211c20119508470806274211c201a424).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSST : treeOK treeRootTSSST ([0, 2, 3, 4, 6, 7, 9, 14, 15, 16, 18, 19, 20, 23, 25, 28, 29, 33, 35, 37, 38, 39, 40, 42, 48, 49, 51]) 10 = true := by rfl
private def treeRootTSSSS : Tree := (dec 19 0xc8e930c6274649ecd4a9098c280240c8e930cd4192a9098c2801c01729b093189d1927b350a0070329b093350648a0050050f093189d1927b350e08a00703093350648e08a0050055284f29b093189d1927aa0870284f29b09121aa085005a2740e0aa4f29b18927a47735080127b23a477352a40500d8b090e9ea4cc9b18a119278703090e9ea4cc992185005a93326844c5290e140d318847921b350c4e438600b77087351e4b239330a0060308735324de48a005003cd4c8e4cc280100cd4c932800c00c5cd48447924cc28014075c43239331e10a0050324de10a0030031f085e4867724dc0850324d219c083005a10cd4c9384479230271090f280200c9330271090f7842801801e11b35324cc09c40a00603284649ec9390f702140c9390f4867021001724e119c083032a12a91a0fc242a7302732c6211ecc624032790fc62cdea911408b319e1212aa3f18a870600fba887091d73238aab18ad53378802887091d73238aab350601386891d732c6249eb54180a1d73351e4b23a12850337b23a128302e71d792b540c0a1052d79290fc62c9c84a9cc1c04a09cc99f1a12aa3a4c62a1cb54200a8a868c6298c9ce1407b18a43a72a119d705014c62b547c684a9cc140c629ca8460c0512a13326c6290e74684a180c624cc8460c0491b5444e7c684a9cc14044e9ca8460c05133212a738301e44e4cc74684a1004506a84f29b18927a47735212a74080318927b35324e12a74060122a1a11764c6249ecd41808284e12a741f9b18a47460318a12a741f4c40126b35324de49d4612a741f0870212a741f4dd44401a4243f188a8726427f37a844702e92d5336643e12840335243e1283013b54cd984a0c0cd484a0804cfb54cd990e0c0cd490e0804ebcd4b5244e90fa8a140154b594847e43aa285029cd490fa110c0cd4a0f0803d13a43c20223e444e84a0c0691710b5444e90f644140b5090e6440c0a6d52439910302b1ea41ca21286499133524387027cd490f991710844140cd471098f8441003cf91139c42128401a90f99171064410071098f6440c03c75335243e64684d949f4212870243e846128302e918c2345dcd4a0fc523027d01c03e84708cc09f100b917683f14ad51f085028cd4c11b50a0f9ca3021801708d17735313e72850335304672830055335283dd13149f41330600fa047c202e3f24f046d4283e72b110c08702d4283d333110400f1e844e8d331d18fc5f42d52728801acd4652b507c4a0f44e8cc1c0cd48c465239110052d4283d1393319105007608c994b1b54ce7323a91764a21200c994b145db54ce7323180214b594aa4688479233060185f1652a11764847cd48cc1c046845d9211f35314a74060339c786844302e0d265709d92742a8e8873507027c9998c0aa9d05f14681e4b542001ed5121b39d0a8c097c91a079080109d70b35064840271509cc0a6ca88647735314870329b352742a08403352a40200d1735211314a740c085012ca64689d0c44a82140a11a90c440c0347044ca6a827c08f0868ce70e291db52240ce7ca6c240e2a82b401801739e112302d4a20df086012ce7c2145d8c0b527c2180ce7c11b400c0150a9198fc24ce78447c0b521c07637038aa4688667ed4860119a87038ad48400511f8dcb520c0418ce790f991844702140ce798f7020c0c739e43e6443024ce7c2198f8c01007a11237243e64440185308c4751a0f0f39df097cad48803045d1339d7084014226a21cd4c529ccc037c0180ce7a21c037c01009b35314a73300c40339f00c2026227325c6a1e1a300c502eb52c655339cc84701f1804b39d49517611c40117735211c300dcd494cc2145d10004c9704611c302e4339cc94702d4b00c50273300c7003015cd494cb520071004b352532d4b04401c501016d4b1954ce730fa91c2111f00801dcd4c52b5d7288703ea01f1c0cd4a0fc52b5d10022a3e873350702d4850053ea3d13837078447f352d4a530802d4a532a1df10e0c502962a3e8732391c0702d527331108011a0702d527331105004a91a0f383707b54140607a21707a9138319fc57b549cc20019f1dcb5444e9cc14042a1e1a0fc433a730501e68a).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSSS : treeOK treeRootTSSSS ([0, 2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11 = true := by rfl
private def treeRootTSSS : Tree := .branch 5 treeRootTSSST treeRootTSSSS
private theorem checkedRootTSSS : treeOK treeRootTSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 5 treeRootTSSST treeRootTSSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTSSST checkedRootTSSSS
private def treeRootTSS : Tree := .branch 47 treeRootTSST treeRootTSSS
private theorem checkedRootTSS : treeOK treeRootTSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 47 treeRootTSST treeRootTSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTSST checkedRootTSSS
private def treeRootTS : Tree := .branch 43 treeRootTST treeRootTSS
private theorem checkedRootTS : treeOK treeRootTS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 43 treeRootTST treeRootTSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTST checkedRootTSS
private def treeRootT : Tree := .branch 11 treeRootTT treeRootTS
private theorem checkedRootT : treeOK treeRootT ([0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 11 treeRootTT treeRootTS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTT checkedRootTS
private def treeRootSTTTT : Tree := (dec 3 0x2846e9d49641e310502e46310200e).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTTT : treeOK treeRootSTTTT ([4, 7, 13, 17, 20, 21, 35, 36, 37, 39, 40, 46, 50]) 8 = true := by rfl
private def treeRootSTTTS : Tree := (dec 6 0x272a55304683e21e31060272a5528463104025c241e294a8c4100be43ee4652a310402e3e528203187046e3e52a01e310500e).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTTS : treeOK treeRootSTTTS ([4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9 = true := by rfl
private def treeRootSTTT : Tree := .branch 3 treeRootSTTTT treeRootSTTTS
private theorem checkedRootSTTT : treeOK treeRootSTTT ([3, 4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9 = true := by
  exact joinChecks 3 treeRootSTTTT treeRootSTTTS ([3, 4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9
    (by rfl) checkedRootSTTTT checkedRootSTTTS
private def treeRootSTTST : Tree := (dec 7 0x2e9f3561a10972164763007032164761567423005015ba7ca6425164cd5140ca61649d00c0545ba742511dcd5c8514011d9d0c850c05489d0954cd58448c01e41804b35611c08c4772151ba540700e).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTST : treeOK treeRootSTTST ([0, 4, 5, 7, 13, 16, 17, 20, 21, 29, 33, 35, 36, 37, 38, 39, 40, 46, 50, 51]) 9 = true := by rfl
private def treeRootSTTSS : Tree := (dec 12 0xca6c24a20cd59507442801c0ca6a2091dcd594a14093093356541d10a0050247735652830245284f29b091d10a0050284f29a47430245708c47605335724c02a5407010a13ca6c249547448c0180954c937448c0100428b93ca691d9508c0140c939508c00c04247724e300302891dc939d08c01005629509e0cd5c9390f8448c01c0c939d090f8448c01405605335724e43e310500b4b08c47735724c02a542e3c70335724e540a023105012c93751950b8f8c014088ec2311dcd5c93b8fa0d94a1c0c2311dc93a0f1005735724d43652a3105012c11744954c93a0f140a08c2311d9d0954cd500798fa132008c01e611dcd5950140bf08c477356542e3c01c600ece742550d98fb938c0180886).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTSS : treeOK treeRootSTTSS ([0, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by rfl
private def treeRootSTTS : Tree := .branch 3 treeRootSTTST treeRootSTTSS
private theorem checkedRootSTTS : treeOK treeRootSTTS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by
  exact joinChecks 3 treeRootSTTST treeRootSTTSS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10
    (by rfl) checkedRootSTTST checkedRootSTTSS
private def treeRootSTT : Tree := .branch 26 treeRootSTTT treeRootSTTS
private theorem checkedRootSTT : treeOK treeRootSTT ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by
  exact joinChecks 26 treeRootSTTT treeRootSTTS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10
    (by rfl) checkedRootSTTT checkedRootSTTS
private def treeRootSTSTT : Tree := (dec 7 0x2c3e82e729e1e31850283e72a318302378788b9ca8c61004a846c8a72a3184025c11a0f9ca887100a119ca080945b11a0b9078c6100a11907080144).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSTT : treeOK treeRootSTSTT ([3, 4, 6, 7, 10, 11, 15, 17, 21, 30, 34, 35, 36, 39, 40, 44, 48, 50]) 9 = true := by rfl
private def treeRootSTSTS : Tree := (dec 12 0x329b092c8b156741d18a0070329ac8a4771567285024c24c559d074628014091dc559ca0c09144ecc2319dc5500a9d0180313b262e2c647674230060222808c6855c622e4c939d01c04b24f04674222dd18a0060324dd4622e72840247519d088b8c0100890c2319dc93b0fc55a0b9ca1c0c93c4f9ca8c6100488b13a0f98b1c08f019dc559d0200b139d098b8c0100886c558682e6c8591d9d08c01c0ca61642e8c559d01401c67715674282f21450081a11c05719d090b140484a13ca6c249d0280140c939d02800c04b24f046740a004010c93c11a0f9ca1002263e84e7407004006ca64681649d01c0140105).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSTS : treeOK treeRootSTSTS ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10 = true := by rfl
private def treeRootSTST : Tree := .branch 26 treeRootSTSTT treeRootSTSTS
private theorem checkedRootSTST : treeOK treeRootSTST ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10 = true := by
  exact joinChecks 26 treeRootSTSTT treeRootSTSTS ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10
    (by rfl) checkedRootSTSTT checkedRootSTSTS
private def treeRootSTSST : Tree := (dec 10 0xcec971caf9ee9ad8038a9764023240caf9ad8a97640239e01807f37a5c72be2a408e7806032bf39f19408c40044b3b22c5eb919b2bdd903823008011cde9718a99917649e08c01c0991764c62cde8c0140454cec971caf46e76d429023803200c654297518c010050ecaf9e035eb11100cafb119cd0c012735e0f2bec4440019e035e8c00c09cd8c008011ebdd46c80378d8c014046942780d79d46300501433378d8b24dd4654230060324dd45e36300400ccde94b88dcaf100b93b408e22e579d445028433b25c67b90a4d9af7530e300802f7694273530e300500cccb9509cd8c0100406).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSST : treeOK treeRootSTSST ([0, 3, 5, 11, 13, 15, 16, 17, 19, 29, 30, 32, 34, 35, 36, 37, 38, 39, 41, 44, 45, 46, 47, 49, 50, 51]) 10 = true := by rfl
private def treeRootSTSSS : Tree := (dec 21 0x6a6b55cab930a20b9ea4a8c8200cab930b55c5aa4a14092bc55a4a0c09c76a6b55ae4806b9e8c8180c32ae4c2fa2d5716a3186024aefa31563184027a2fc2b9288272a31ae7a66ad548023bf0ae4a208c89ee8a999ab552009afc2b90a968806ba66ad562208024c2fa266ad56518502816fa201ae7a5b27222a729b0931549028827bb29869709088860050718a52a912323092bca6b6880802222312d9b196b905030ca6a44c65c24a20888180074a62227c2480695eac01809e01a5c24222ac014017092222912b004034c24806cde9c8ac0140c9e971562a6b9278050245717848888f092b1a01802d48889e01a5784caf680b551c0a6222780695e1009e01a52220c0154a629e095e4dab5514092222912302d4f2bc50349c88068c0b53cafcde180cb16b37848e2215b53c8680700b4b3b1e13156e1a0a329b092220a00902e784b06831562205022231102034c309201b356221e10a0060309201b378a00403252c8b15737ae4f29a882f287024806cd5c93888784280180806cdec93280100cb15737b24ef284024491cec971c2fcab8c8140c2fcabb258c81006f0bf2aec963204016b55c5aceccab8c81402ed5736b194aa63205012c2fcab46e2a5b55cda1801652a9115cefc11ae32060144ee470cd5bcac448c8180c55bca8c80c0b51c2fc93b91cd5950a44180c2fc93b91a50100cafc3156940302d04ec5aceccaba0da4a8c8180cabcdaa0d8c81009b2aec94aa68363205016cabb55cdaa0d94a1401708c4a6c96d57168502894aa446b356d8c89cd1804b2ad1a2d56c1316a92a720700794aa4457318d9c88f046b1c0531573b28363204033568342005c448c80805324f11232030124e8470b04c551001d1233b25c632241c402c9632241c301bcec9718c80c0b258c80806ceb25c5a90d8c8100c283641efcac963205016b55cdac65bc790d8c81804b2be846c94792d571686028a0d907bf246eb55cda9c81c016fa11bb356913194d90602fa0d93154302da11a44b25c55100a01c55cecbe846e3641c08c81c0be846e364cd51c0140151be846c1291e4b55c5a9c81c0be846c129c559c8140072be846c1315470050111f1573b2fa2942300502fa33563003026b25c558c00c0a2fa31569427204007be8b86cd59509c8140167131573b22a50aca023c1ebb29a88090308eb4002a98b1573786014a50280af28f0c55cec4ee1c03ab023c13ba6362a68833547026c55cec950a4aaf24eec23a0d2002308c0af29877a5b22a53a31548028c55ceca0d987023a50180a0d987023cd51009ac9661c08f154402811ecab46cb55c5a80778da4a8c8200cab46cb55c5aa4a7871801d1ae018d7ad5716a3206030c2fcab46c1deb55c5a8c61c0a2780778d1afc23211acaa715480144ec470c5580778d8c81804ec470c557871001cd7b156c463204030453b308f156b4201de369287032af08f155e1c40287ad5716ac46322736f1c602d5716ac46722f1c5007b113468c8bc710047156942734301e130bf24ec46018d7b1569427208013b2942780d7b154501e21d346bf246c429c5518010132d573693cafc2b44a94782236310902fc2b4478936ad563106028ad1c234dab55807bca9cd1c032b4708ef2a78136ad5622c701f9cd88b94a807c23cd5c931c0c23c9388b9ca1007dec2345d80778d88bcd5c931c0c93c1180788d10015e3622c48f354403044778b132ad1c136ad56728700479a4ed56b4440301de2c4c93c11bca140447c2f75111e3629509e0cd5c93200c2f751c9378d9d01403222c47b24f0467405007050cec971c23987100b25c239870c05b3b25c708c302c9708c20163b3b25c661c302c9661c2016cec971080b2504058e273b25c661c302c9661c2016cec971080b2504058eb25c55a0d987100244c55cec21da0d987c03180471573b0d9a941d2300c600d9b355d2300c402606c97156636322b0c5033b25c6634302c966342016071573b26363004011c308c876f1c0af3571950a66348014ac34e8b25c23c55987180c034e8b25c551000434ec9408f1544030a2c4c3ad0a708c877156736f1c80300d3b3156941d2273460013282e61efc13b00ad0a7156720802fa0b9b15694272070060041e83661efc13b80ad097354702fa0d9b3565407005004c2fa131c0ad0100be81c0080107be84c3ac01e6946140a05c23ad094b11dcd59cdbc71c0bdd10bcd59509cd14006f1c0ad09cb104007406).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSSS : treeOK treeRootSTSSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by rfl
private def treeRootSTSS : Tree := .branch 33 treeRootSTSST treeRootSTSSS
private theorem checkedRootSTSS : treeOK treeRootSTSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 33 treeRootSTSST treeRootSTSSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTSST checkedRootSTSSS
private def treeRootSTS : Tree := .branch 20 treeRootSTST treeRootSTSS
private theorem checkedRootSTS : treeOK treeRootSTS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 20 treeRootSTST treeRootSTSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTST checkedRootSTSS
private def treeRootST : Tree := .branch 18 treeRootSTT treeRootSTS
private theorem checkedRootST : treeOK treeRootST ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 18 treeRootSTT treeRootSTS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTT checkedRootSTS
private def treeRootSSTTT : Tree := (dec 4 0xcd6a2f56a4251ae4889055c02001a5a16a95905100a2742a5521a4157005015).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTTT : treeOK treeRootSSTTT ([0, 5, 6, 8, 16, 18, 20, 21, 22, 23, 36, 37, 39, 40, 42, 46, 47, 51]) 9 = true := by rfl
private def treeRootSSTTS : Tree := (dec 10 0x2d5b36805f2bcc96e46a3642522090336b25c0b65324252206029c9701ab9190da16488180596a1532fc91b8d912217007011b55325cda409c97b91a0d48820022a56d5a846f3099325c0687032bcc568457004011c97a1140954c100207cd6a2f36a5494254885c01c0549425a0d4881002161ea5502405c40071aa46858791526d4afc86940688006968595247004006a2741a017c8c54992a4685921880273152506a84521850084099d71c05a8486140195).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTTS : treeOK treeRootSSTTS ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 39, 40, 42, 45, 46, 47, 50, 51]) 10 = true := by rfl
private def treeRootSSTT : Tree := .branch 38 treeRootSSTTT treeRootSSTTS
private theorem checkedRootSSTT : treeOK treeRootSSTT ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 38, 39, 40, 42, 45, 46, 47, 50, 51]) 10 = true := by
  exact joinChecks 38 treeRootSSTTT treeRootSSTTS ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 38, 39, 40, 42, 45, 46, 47, 50, 51]) 10
    (by rfl) checkedRootSSTTT checkedRootSSTTS
private def treeRootSSTST : Tree := (dec 10 0xb56c5a019caf329b11a8b9099c8240c5ac9902da4c9099c8180a5901ac56a0ba91b27324247015529227c9901ab1190ba161c05a9327214b716b266c4682d5248008a0b9075b154cbf264046c5082004715a8bcba94a489d52590070315682d4219004011a54227409571a0b140206a95b56a11bcc26441a5081c0a1140954c5081002161ea5502542040066315a8bd5a94a489e41590070285b1554224159005011a16a90508905100627).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTST : treeOK treeRootSSTST ([0, 5, 7, 8, 9, 11, 12, 16, 17, 20, 21, 22, 23, 25, 26, 36, 38, 39, 40, 41, 42, 44, 45, 47, 49, 50]) 10 = true := by rfl
private def treeRootSSTSS : Tree := (dec 22 0xcec97190daa3bdfc9b180cec971bdfc9ba8d14028d92326c96f7f26c501b3648c9b25bdfc9b85a1805d6b7195a86f7f26e3264347012cec971c9b909100b25c9b9090c06f3b25c726c302c9726c201b3ac9726ea364244017b56cdac65c9b9091404895ad6a1bdfb918c990d1805ad6a1bdf909100aed5b36ae46a364245009633b17c51b96b5a8487f26ea36424900dc5acecc9ba4c9097c8180c9bcda9097c81009b3b25c726c302c9726c201b92a8cc9499087f3685018a716a121fbd6b4ca57b11aa424802c5f16a932425f205029c5a8685ad46c5e9bdf18091acec971c9ba0d8c9140b25c9ba0d8c91006f3b25c726e834402c9726e834301b2736b19726df223245012c5acec46ec9ba0d7c81803736ae46836531f223246018a11b17c5aa4c7c88c9180688c999715adb11aa32646a1bdf200c9996caa3264c5a140a72665b11a316a3245008a33b25c726e83632611c6033b25c688726c402bceca8da21c9b100cecc9ba0d0c020db25329c9ba8d8c91405ec9715a8847aa3245028c56a211eaa4c9db8c918069eaa3325264cd6a21757c9b1c0aa3325264c97a161406e169d5f26f35a532324600e85ac97cd694c8c990d1804b36ae45d5f26e8365323247008a917648c96a1a1614075a8c90802284f3b25c6f76a36324502c96f76a363244017cec971a8d0c0b25a8d0805c9cec9717488c9100a715a886f7632440315a8bc20096b35a8bcda99961223246018cec97166e5e93687488c91c02315a8847aaf765663246028cd6a8da217578c9140757a0d8c90c0207aa32420284c6be858790d66e96c5e915a8c8200959364a571d68c814048d9161d1bac963205033caf665b11a161e415a180a325ee4561e43440325e41c20291d6a11080a283675d61c30064ee665b12a4da276d61f214701e5b3b12c577683611e414c8f26c801d5cc1726ec4a4345017757a0d587905c9bb121805ac5f35b15683641cc1726c7009c5586858791d2233055ec1c06a15735879193522233315f26c8012b99364445b178c8855c561c0221c5744590d100d3046d751b276f26632611c602d751b326e32611c500e9dbc99b118c9100c9bb118c90c039b45d6a19dbc998c914045d6a1c9b8c9100397c5a76d46cc9b64d84718045d6a1c9b64d1005cd5ad6a19db359b118c9180c2f1d6b4ca726f16ac4593470099db359caf223b1175a1d61c05af7488cc5611f1591b326d9348011a50263561bdd9db359c561c0c55a502639db359140231587bd5250a5934500918ccec9719eea21bddc859091c0ba7b25bddc859091405f3b25c6fa3216424502c972164243017273b25c6f77214402c96f772143017cec971c850c0b25c850805c93b216435d227bac968586016ba736acd6a21549c8591d1c04e15715a8bcd91d232173b070335a83721647440134694889e15735b195026436fc88012cec4b1a2140991d14040991db120c05f15b3b102430335902420133aa40990da16c73b05009c5222140990d10048dbddc8546c221549429c569cd20045d221c5640910034c072652b315a885a764263a8c9c800c8c99216994b158501245d6a1c99c569cc8c918032c4b169d4682d9ca73232470082e48475b14ac45d6728cc1c046a45d91026c4b15a88673070117715a731024400c06846c48b9161d9c9d6909c08c8016c559d0a0b8471008559d00805f15878682c300a409561c56a0b1000561d52630109c4013b12c56a21640100ac6a957d085a2641d6a118cc652200855aa3250652100198573b25c6a8e886f7406e414702c96a8ef7406e4145017c56ceca21bdd01b905180473b25c6fa2415b00502c96415b003017a2fcec9056c0100449a50aa3c56a21bdd905180c56a2f42990510025ab9996c429bdd22301ba169052005ac959023ab15a886f7641470256408ef7685a4145016a335a8be1223a90959ba414702e6685a542322414501662542a8f35a885d5e414601d5e85a5424144016cd6a2156a4259051400558685a41630040284e742a8f15a88406641460006685a7424144016427561a169058c01404e15594aa424144018567).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTSS : treeOK treeRootSSTSS ([0, 5, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by rfl
private def treeRootSSTS : Tree := .branch 6 treeRootSSTST treeRootSSTSS
private theorem checkedRootSSTS : treeOK treeRootSSTS ([0, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by
  exact joinChecks 6 treeRootSSTST treeRootSSTSS ([0, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11
    (by rfl) checkedRootSSTST checkedRootSSTSS
private def treeRootSST : Tree := .branch 4 treeRootSSTT treeRootSSTS
private theorem checkedRootSST : treeOK treeRootSST ([0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by
  exact joinChecks 4 treeRootSSTT treeRootSSTS ([0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11
    (by rfl) checkedRootSSTT checkedRootSSTS
private def treeRootSSSTT : Tree := (dec 11 0xa0fa957325b0262954192680200c16a8fa1c9541925491801b05a8715aa55064a2146027a957283e6262685946180b3059c5655064a63e216b0070143e64c955c885680ad69461c0c157329a85a550649a00601572519a003030715954bd20c0715bd40801d495c5655324c64a43da00601c5643e519a004030525486c9c680100292954192af215aa0f549180954ad2080ad40401d42559541920c0488c2fa11ae43eac9c2629461c0470a0f9460c022e).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSTT : treeOK treeRootSSSTT ([0, 5, 6, 7, 9, 15, 17, 18, 19, 20, 21, 22, 24, 26, 28, 34, 36, 37, 38, 40, 42, 43, 45, 47, 48, 50]) 10 = true := by rfl
private def treeRootSSSTS : Tree := (dec 18 0xc16cd880588d98fb93bd271094e5c0280c1680588d98fb93bd29505c02005af6305b355c4253ae4e636015700900962f94e55cc17b9398d80588820062f94e55cc1780588d18042ccd8bf05ab5c0b9c94e805888200160b9cc16cd894e5c01804ebcd8c1788d98fb93710ad254e20041ccd8c17b9354e98d18024bbd8c1671054e3c88855c01c0bd8c1754e3c8885140b2f61702b5a214402216b002031ae63c88907305d538500b1f05c0aea54e973612222147033615392222157005011cd8c17212ad054e1402f05c0ad0a9538a162206007a6f4888aa4ee73359700602f4888ae4d7004016bd2222cd5b935c0140455a90948497004029b93a20cd52127101402ca5a84ea55c4005e220600796f4ab5b05dc56e3e234602e72f4ab5b05c402bbd8ad6c17715a8d14024f212af05dc56234500bb9c56abd2222296140964ad62aa3c88957305c60074ab222918c1794aa95180a5bc1700aa9072ea20cd821290e200a20918c17212a8a1406ee710a9a3a46005c8486017cd8c1771000a4881407104885c00c05f05d629220301b3b36305dc42234028501c422357003017c1788d58a0c06d0710a0fa8a5b05c022268e9182001cda95325c16a209182126801c0c16a2091821254c1404709288084aa425305034c16cd854c9504886801803b3624c0d8a880849a41530700bc1654c95088d68014069088d54c0c02e236530a00303441068a00fa16c088a4615307007cf05f298c55a42a296a24612188016a329a460c56a412186001296c1701a91898c4861807705f271069531629218603059c4153121840014305a8710aa631219700603059c412197004010c17710a0f98c4861402cfc1771098f54e58a486180c1671098f54e48614005700a59c41218402553059c4263ea4d539219700702a4153921970040291955a872e36acd894e4883055c02005a836acd894c488140cd7c16a1cb8daa531220601b94e305c9cc16cd85c0180c97c1694c0c06d072836acd8c1794e3c86851c0b2b5a87305cc15a38f2060305a870f20c1440015a83c86800c0cc7ad6cc636ab9c01794e3c8685200c305aa3e871701a385312187016a0fa9219a00403354a950715cd6bd288d90f5c01c0950715cd690d5c01402735623643c84a5405033c97715bd288d90f140c9771590d0c025bc9c41a5c0cd688d90f2121c03736907325e23643d530603355c4223643c401455c6904ccc9790d14024bcaf7153136905c090f2222962001da41c5533325e43d62921870324cc55c4243d21850015725c06b35a532f4883c63470325c0692183015292c17cab4883ee94a255cd8a0d2005f0cd8b8f212a0d289180357c3362e3c84a8355306011cd8c17b8f212a0dacc24a1c03e5395250ad220fbb36305e8348006c17cab41a3153c8140c17acc3c80c03d7c0e6ab30f20400ac1740954e3c8100187c17c8e690a0f54c24a4861c0a0f40954e486100195cd8c1754e950ad220f18d285200c1754e486285100554cd5313c9750d19269020f24a200cd54c9c9720f10099222a36880a26539acdcb8caf05e220902a36880a2736a532220603368eacc94a260c17c9c88d1c04305f2acc9736a834a24f2070305e836b30a24f20500f20a26a1e220fa1cc97c0e6ab308007cda3a5b9ca8d809888180cda3a580988d10041a38f222243007c2f3252898077336b25cf2223480077325c83c92af3050074af3252aa46e7288336b25e22080325e846a2af32220500796e).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSTS : treeOK treeRootSSSTS ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11 = true := by rfl
private def treeRootSSST : Tree := .branch 39 treeRootSSSTT treeRootSSSTS
private theorem checkedRootSSST : treeOK treeRootSSST ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11 = true := by
  exact joinChecks 39 treeRootSSSTT treeRootSSSTS ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11
    (by rfl) checkedRootSSSTT checkedRootSSSTS
private def treeRootSSSST : Tree := (dec 21 0x31633b306e93aa1e625d2070306f362a1e625d205026c58cecc1ba4e748140c1bcd87480c098ec58ceca4e989748140cd89897480c09ac97160ea5d20400e073b25c4ea406ea366246030c1b02b1e6368b25bd87481c05b06c01ef63357194ea6635d208014a0d987bf06c0631cec4ee54e74824046a57162fa13b0ea50ac799d20803162a1efa2939d20500a6ae4e83661ef63354e950ac702f6284eb41538401ab99368cd894ebc71402ae67362fa253a624502b62e665b13a90a4e54d9806ef61d20902a4ee66541538d9af6060185e994e66e36a01bbd87481c0297cec9719870c0b259870805b3b25c4202c9410163ac971566343030cd5c65bc798d100533b13ba83661ef7450114294e8987bddc551406a83661d3b99950af3546018959b93b17a5076f3661805e4a5094eaa3b33c564ee366bdd01b240b25c563a9bdda8d6c0180290a63393b099af77158601aa93b999508ce366cd618036acd694e0c02988988685aa40999d5c06e53870006e16335a539024500ea90266368cd894e140c5887059b0177653a63460145a84ee3666c05dd95018058e550253b9d5f06f3628347008cd586858798d4ee7579501c0913c1996c02b5a8a95266c58bdd200c16ac0665bd8c55140513a16aef765671545024b13aa3640266bddc561808b05a84ea5499a1623006013c1996c4e88d8c55140c1996cc580c02a84c9542013228a93266cd9c57a4e848180a93266a578481009aa4c99a53a95e1205017a57c654c9848100c574c98480c03e95d32612030173aa4c998d6653a95eb5860193664c9bd8cd6c653a98481c004d99327363194ea6b006031c2f858ad6c65640a932661c0a0d9932616335b06d70253870099a16305830284ddc58bc772cc1ba4e64d4c9748200c58bc772cc194c9140a2939d2276cd66f613246017c1bb1364d748100c19b13080a276cd66c4c3017b1364d9c80c0c16bd8c16c5572c4c93a97489cd20007162fc161db02c4d539935d2080119cd640bdd72c3a9c564c91c0c56b136c064d100462c5586b587429bdd9db359b1320090cc21a16c584aca902669ce640200858c16c529ce6401405188705ac4c942739900600cc16a13b122e69d064018058e550253b306716282c600e550253a03013231561a161e62d3b12667407024858c16c522e64c99ce6401c076a8dc4188479894e859539948801856735494e55c7616305894cb4880216305953943522c501154e50d9d025348b1402539cd08098854e9d071d8581d62531806907153a16075894d435948701864d9ce94b5c041c5612531c0c3064d9e52d774e55c1ef6094c802c50d652bdd5cb1d68559d01c0587855bd29cd10098d6652d776f1c402c93086b4af75c4170094e538701774942b4a53840084ab84742575710093443162fc16ad902c7293aa2e626720903162fc16ad90293a62e72070142e64c9b1cc16c589ce6401c0570640af16293a62672060316273a6259004015a70640ad6a13b14a489cb9af608016c2fa16c584ec2e654e50864020046c4c954ea67214af06716282c803162c4d53a82d420501122f61c42b5aa4d5394206010a95394203029ad6a1cbd8508100290253a153942040086273957075b066b52f6094d72c80306561ef5153972c5011c169d07150c0c167100803d0715382030c16bd49ce0c0281407).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSST : treeOK treeRootSSSST ([0, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51]) 11 = true := by rfl
private def treeRootSSSSS : Tree := (dec 30 0xb9ecec71db667c863132ba20c1ba8aa4e2c099f21dc58a8aa4e140a8aa4e7c80c0bad9aa2a939f20401dc58b5d72821fa8a14035acec728819b9eb663292aa7c820095eb9c76d628819c2b3267e43aa289023c1b8ac72881992ba4c62d2aa21fb9e2806ec8b36b162d764c1eba88087ea2a930a033ae4c1bca6b58cda72e7c88a9a20240cab8a9a2099fcd81407a6c65b22cdaa4a6f27aeae476da2099f280c5a76d92b99f89ba4a1806a4cecc9b8b17ae3a476da4c8ea66099f28090ea4c99f819cde89b18076e723ab26e2a5d9267c60268b362d99a3a4acc94aaae72881f2226ca01891a3ab32871f2226ea28701a828ae4cda99f89b94a18092e723a8c94e9198267e26c702261d6a162e7a5b23ab26e2a598267c901d6a16326e2b1982e78600d85aa4c99f81995e89b180763a8c9589198216a67e26c7018b9cb25797a4c660c9b99a91820026c72e7977598087e26e162630800f5f1633b2d75cb887f06f23ab32928901bc1cb2d62b32929f20601b69db5872ec1bcab21f1809b3b25c4aa6d7726c502c94aa726c301b9293a3333b25c5cb9db726c7022cda3a372e62d32b21f94a1c094e8cc72e0c0898a57b2532375a85872e21fc9b2005dd72e21f8581003d73b16a6b6c721223aab92066e78802c723a8885a9a066e786017b9c8ea2216a6b56ae41809ae723a8885a9ad5ab919807018b9c8eab66a57c65221ae41c0d2e723ab35ad99a86b91981e5c8023b9ececb66848100b66cde8480c076d9ac72120301ab66660b9c84810062b85982e71e5c402372c79766084889b1405cfb9ccda8c886ba57c65180c5a86b2230c0b695ec963221684017cec5f172e5ab8481403cec2fa212a066e7b3b17c5d90e8cc9a26ca02e797b1d90e8cc9998226c7017cdeb99b17c56a20bca32690e200262c562a121eb9d9288233070335deb9982874889bc8e98c58a2006715b3b0a84876f3233b26c70162af321223384018b17c8e58a74810064ec58cec88d7aea2021dc8e98c200c51bd892ba16429819b9e5ec6a68c82405deb99828ad06a69188c81c02ca5a8819b9a42b9188de5c7023624ad6a208c889b99aa571c09ab429296a2066e7a5b226e360801eb2541a8887648d87ae296a20200ce95ec9726ef62321d6ab5870188dd217b326c4011b17c9b41a7488d81402cecab99a4298ac94a7487aea20200cabb252a941a7481403b15ab9107233a1233797c4abd98226c900e8c88626e065e5dc406017c56ae4819cde8488dc180a90a61296c4e8e06737a26c701ebdd92b58aa502235de89b8192005a93a3710ae1217c56cddbc70107315dd22338400b5e9296ad022310058ecd6ae43668488dca57180364a57ad68c81005a15735ab91c8c40235ab85598d89b1007a6a4e55c42b58a5de36666074889b24098d74889bad6715140999ad071d222c58cde36654ea4a20036621d715cd81009b15267d09725dd92a8db8b35a88080325dd91b8b35a88107c600d94c99f42a6e25dda161806616335a88107e26dd5e630700f75790eca68cc6336e2a207d02002f358a85d5df4323a330601d5df432396284019621757c9bcd610098ea20cd87d0c8e98ca8a180a2099fcd80c09b361f4323a528400ec6162a3643a53267e26f35870336223643a630400b88d98ca8a94e100c5db9cc97c162aa6e2a2091894c200c9bc1772e58a94c14038a5a43688226f25c50246e66909725dd9188db88a5a880801069d5f26e360a58500eca6362a2069094a140c5636489b757855cd695018036489b757cd51002cd93358a8626c401d89b75758a9507151406588562a63626dd5dc40600f362cd871054e94a140c544f298ca4e93085d216c6e7b3b10a8902e7b15b3b10a4e921206030bdd90e98cb9ecd6c21a901c08e43a98888715b0bcc9b378701dc9cb22a4e98c74842ab9ec162006643a98888715b0bf37907070315b08737a938401e21dc16710a4e100654c58870cec21dc8ea4c180748858c8ea4c1005f15b0848769384014cec4eea4e848100c315b0bcc4e93a120501d3b0be4761216cdcb93aa2a7298802e71d222a729b0585019c2f858cd6c9cb937481803a6cd8870a90c8e98c140858a90c8e98c1005f3621c329830329a16020179b3621c32383021632382017621c1608098e621c1636298c94e14075887059d725384033621c0202160101745887059c42538400e52e73298c950ab3585010733582014953c58cec8a93b298c21d9307ae42a240cd8c8e91da9098c1404e9488773624c32985026a657ae4ec8a94329b05a880876460902e4f29b05a88246254060134eeb25429c167481404eec169500c04ceb13b9ea500c0b930409ae4e5402023b254290803b0581cd6b537efa57c652218dc90d200c56b537ef2218dc1407e95de94d91f22372d58601bc56b537ef6a15de8dc180b56c5a080c5604052d58101825acd6b537ef6a16608dc7971c08f3797c56b4d91a8598087e26c800d89b819cda7978cc140819cde8cc0c0c9e5f16a06430315c1034257c598232226c4014cda4cc7c88dcc5714038bcde9715ad8a93643236a11c0c5acde3648cc1002f37a5329296b4d905009ce26e065e5f3584020673782032c5666089b0c0357c598226cc4c400b797c562af66031314027358a8488f15cc4c500e58a848cde3648cc140cd1a577a56608c889b6931808c889b8197971004654295da4e320400e6608c889b7976901402e578d9088d068a5850335a53237243626e16b25f35870243626f36b25e330500bcd62a18dc90d89b14053358a8643626cc4f25c601190d89b950693c97296180593cd6c65c9390d848140c56c938480c07f378d9324e120401195e41ccd6c931008e942578d9324e220501636241c561cd6c931404f359e4b188d90885c40600d052c1775c41fcd888d4cc84a1c041c85875788d4cc1405f3621c1629f42234503371d5f0858cd64df88d1809b358a8653137d07325e2347012cd62a19507d3c9775188d1c093085845d7323962907d33070324dd45f4030247e53237325deccd88a870447033797c0d8a128400fbb05f271162d4a23562a53070325ca5ad4a2344024c1162dc9c8cc58a1407dbcde5f062d3624df75c8ce94a2005de362b588dc94a1406ec85a39162d58aacc4df8dc7972004df58a8588ce1007a339175778a58c4c50116b08d845d690956293ca235e4880162a541a4d846234501835e5dd8d869394a140b117577ab41a4d628501a5a371586235981e5da4ed5ab44802372d4eb46234403488d660797855cd614046b86235981071e5ed4c600fc33621c323a23440216323a2343017cd887088d0c085888d0805d4621c16c9388d1009988705933253a234501d858c16710c8e4cc1407f27109533335a235e486012458c16c9388d7929501805a578d89071587358e446030050c58b5d72c21f81935ec1b68eacca4a280b58c5a78da4a7c8140c5878da4a0c07b371d21f81935e68ec9ba4c1c05f270e6ad61e36b30503239e36b30301eb5868eacc0c069c75a39980d78401743169db56acaa726cfb1980d788024a4e8ccc56b5d72c81935ec9b20035e75cb56c8e8cc140422c1b3c875cc588cea4a5ab66035e24081935e71d3dbc56140894a4c8dcc9b3f15ad6a166035e20081935ec9c6cfc5a8cc1802e064d7b26f16962a93060092a981935e8488dc3db180512c562a181935e4cc8ce18081935e4cc58a10064d7a160a59332338501062158a3ec78d8cc140ccc8db3f158a85980d78601281935ec5844ec9b4cc58a1c026c3c877163239e35330603146064d7ab46c7316a320602064d7a372c44402281935e8c885ab111405e064d7a12237315ab4460145ab81935eb53b1c8481803c886064d7b158e46c4c6011b50ae169372339181935e1c0430bd88c875a4ec42981935ead62004da42b81935e7488d81802e064d78a5a941a4e320601275162381935e296ad06931c041d223611b0fa5a40a59e347033cab41a4ec78da4a748180c93ad069d78d1004315b05b163239e36931d2060315b239e369304022621c1621da4e78d14053161332939e36120501d858c16710c8e78d4cc1804083f15ac4dc42939e346030c93b0f21dbd8c16a5078d1c05a941c5715b24de3612060215724dc41e34401020fc5671078d10035204ccec368b5d21fc1bacca4e1c0cec368b5d21fa4c140ccda087706eb32938500da087693030336706f2acda3362d7487c6026c58cec368c8ea4c748180368cd87480c0981ceca4c971c9b01fb5da8d1c08a9325c6b8487f06c0b58cea34801dae1c1bc8ea4c631b5d72c21f20087021d72cc8ea4c14004cb9ca0bb25a8dc1bcab329b587c82406ee2e5b1c7726da01f20ca6162a34901c7487c06e162e2ea34600f5f3b25c5cb96acea406ea361208016aec7006e93a120500c5abb9cb25a8d1005abb1c08031bc2d62fa1cb3168ea4cacba9f20801a3a932f62a2df2050175adb1cbcca4ea8b1408b1621a0baab32938502162932a2c301779abe872e62dcda3a532b36a7c820062d32ba1c68e7c814068d66e71a3a532f61f206017b56cd936ab9cbcc94e180898b58cda75cc8eacc94b8701c0acc94e6b362d10061c75a3a16172e5305017858b5668eacc5cb1406a1ad6b4e94b5d9345030621c1675cc8ebcc94b180050858cd6c1b3ee01f71dc8ea8d94c240b9c3db858cd6a8d94c1806306c07d77736323a5306029c9bc175a872e36a94c180c97c1694c0c041b4e95cb94cbdf20f6e16ad59934802532f7c884f6e95c5034b56ccb94ca4f21f140ce932f7c88726d93732c60325b194b3e932f221c9c1800616805f273359b3e530601348ab5d92b8a9868aa399fc991c08a9b66aa3ae1100c2b91db667ea8e98850268a9ae4aa3bdfc9995e1806e2a5f99d92a8da872665787017c56b667ef8a96a1ae49591c0772af16a1a1cb2565db6f7c7025b1c75a86f7c40172b169db65b32ade262a5ca267c8031c1996ccab7898a95a899f69d2005ab6657898a999a140759c5a76d86bbdf25ec9918069dbdf25ec991005e1ad6b6f7de24401d76d72ccab789100c59c2b59cb1d69e2450193308685b162475cb22a729a57880308685b1625b1c74500aa6295e264b1cc56140c188705af75cb1e24500c0729ab91d6b0663622a56a25788022a56a329a57a46050018a999a01995ead6140c32bf066362b59d68502f630582001316c9c8f0ad6b5866578988b75a20088b95e26371db5614089e2637216a22e5645030c198d8ad688b95e75a18059d71885525e9622f058600141d7236215663e98a566b58701d72362156b5a93c500c858bdd7153e688b95e18004f9a22e579c56b005031c2375c86b01998b140ca98a37158406657b158602550f9222ef7e37326657a16ad5880243e98b26657840326693c200c5a43e98a37158656450237158693c300c5243e98a57957324c50157324e93c300c06f7d3b637326642c50324e42c2001c96b4fa5a86f7c06727252c700a496a329aa55f01a76460601d92859f5430246808d8c167d51004007ea3e6ca47440227c06a16243eac1614076162475c54f9b05a30060147d585a4f272390f14055cc9390f0c0052c2169d458a16a8f73201f1c0293a2c8b16323a731f00502c8b16273830273a798c8ac7c01008ac8b1621a2632738501ac8e9cc99f640b228581805f08685b1622b323a631900701199f64032742ab22c56a211c0956a323a731f004016a273820273a798c7c00c0896a216323a630401132742aa167c010095385890e9cc99f019c16c6249e20076c8b06716323a475ca107d27a630900b9d071d90e621c16c6249e640200c1949ec5871090e1402d4c8e4cc9d071d858c167927c02007d071d8584cc9ce1406b065279f41c77239330600b4216305ac3f239f00503087239f003032621c163ec7c0100a2162c3f159f42730501a019858c16c4f9cc14076163059c4313e73990060147d071dc19b0fc58c8e4cc1c02ccb22c56a1384a9d07e6c9949e91d2409d07d3c9949e29614042741f4ec3f158a87264600c9305a84f29ac89278a0236247674090284ec8a36247562a740601ac162808d8c937929d01808d858a9d00c0690c198d8c9358a9d0b0f180c16c939d0b0f10004c599c2a296a2c8a73157d27a460800a9ec8b265279f54502467058a9cc55f49e8d81804306527962aa3e462730601dc19c9c58a9cc55f8d8b0f1c031b8dc55fc9949e85a90f1808dc56149990f1005237157e16b26440237158420143157f26622d27936a43c600b88b49958a855c9390f1804616907326622d278a5a43c700dc9c4274cc56188b49e90f1c00637324cc9d07c064a8642c70324a37107d331a84a5994984643c801949845a4243d628501662358a8556527101409d072160a5994933263c600f99f54c8ce918690652180a616285994a43a630502462859948301bad8858b0fc56c1901f71dc8e9cca8b240858c16a8fc8e9cc7c01804f0652b007f16323a7306029c9c652b0fa8bc169cc1806704ac9cc0c0a5b85a019c9cc4f9cc48b1804a16194aa3da38402169948201268e040a58295cecb5d21fc1bc8ea0dacc289200cecc1bcabb5d21fa0d180a887706f23a836b30a2460306f2ac876834402a67162d7487f06f23ab30a2470306f2af162d7487c502a3306f2acca6d62e2e834a25f20801bc58b5d21facca4ea0b2891c0329b58a0b2897c81406dac5a76db8bcecc9ba0da4a1c0c5a76da0ba4a1006a4c58b8bcecc1bc8ea0d7488cc200c587488cca0b100691b99cda3a362d32b36821f24a200b99368cd88c8100458c1bcab41a7488d8b8ba0da4a20041a7488d8a0ba4a1406ae64da106a32040185b239a76d6332d7c1936b30a24800b5ddb72ad93440245cbcd8c8e64d8cc14046b41a7636193572c50164306f2aed6336a835f2060306f2af362834401ecda76dc9ba0d10092d6336a835f223245018c1bcab5e97488d8a0d18059a76d617c32ae32557c60109b26f05dd6a363355f40fba83652890326f05cfb9d6907f362834700dc9bc173ee75acd8a0d94c1c02b06cfb9777361f42834928700f4f16b32d7a4c8ca2487f26d93480172f36993633092850105e96cf21fcda8c914098fa572e52888d934501632328955fcdac976cf1804f35715cb4b26cf2233193470114b065f43239a76c3f16282c928801f43239a7683c9285013b0fa0b6727d069d140919c2361a42c3e82c502361a4283c301359a3953236194a83c9286018c9748b8cc55f41ac4f24a1c0495c588f06cf54e21dad064dccba4a24054e8c83dbad064d140615c572e320f6d93692860125e96cf7488d846bcd51809b08d845d5f355b3e528601777361b3c300f4f06522d776360e54501948b5c201245dc19080c9553169db70672ae82e3246030672add6a82c401967075ac58a0b8c9140572ad4a5d6a36282c5016670ad4b588c955f75a180432acfa2d6232557dd68602655fb54a4fc5ac9994b18049177066b5293f15652c60144588c955f75a4f2954a0f1c04e822f624ae859cb15aa2a489e6680649022a6a55ca089eb01a986031c16a1c56a6406a6b229181c0570be462b5990298889dc54702463059c55900401552fa1cb2b90066720501ca2722b003031ae4019c2f9c810051ca13ab0919004015cb0640ad4222b1ca13ab160702a4ec700662204030a93b1c214bd86401405cfad6c1901a4ecbd87159c81c0c1902bb139c8100c9368067059c571605015c58bf05ab640b135081803ccc16a13b229183952146401c04e890e508640100c8e5715ac4e221900503062fc16b1354e508640180311a13b222e6c19c58214ad054e200ad42222e6c19c581407684ec8b154851c40502588852b2e8c199187151806cba54227c16a0b918a956801c0c242e8a54227100cb05a82e46315542050115a89189d0a956801408ec88ba2463154851a40600bcf16323a4c22b0852a40a00702c8b16085243aa28501a6402aac5821490e140759c1ca2c8a460852a28601b64068ec9c42ab229182141c05f067161c43238029420601c43239421900401767072c58a5081006cc372ae4c316a720402b9316a720301ac5ac199c80c075ca3267093168400dc19cab329c5a9c814033267090ba1cb316ab30600bae42eab1cc5a9c8140c32be872b93064c9caa86023b1cc19acca0ba8a140b1ca8b080c0aaa87306430233ee640693caf529227715c5690b200715bd4640693100680040ce3bd42222e4c55c9364018047271069900b8b158850600d6907154ccc622e4c992141c02ef3292b16b26642e720602f3272b2643023b92c99c162a74da45871588b1c0c19458c9388b58a1404706727106916222d628600d611c169d0715c9388b180611c1671088b100341c197104cc88b58a140c167104cc88b10004f9d071564069339188b180c2f3272b267044e6a22c602ebd8b5368e9ca55cc1988b1c0b10c19cab7282ea329b58c5a9c82006707282eac589cc140558b5ca0bab066b31420600f2e8c589cca541002e8c58a4c0c025423162a2c301d7282eac585081003c1327508b1cc9901aa8b180a8b5086400c03d75abc5a3a9b1c019a8b9c81c0c2f6305ad51901a3a7332707018b4e6b064302c4293c89ccbed5b16806727070326406b13e730401548aad458abd8a9390e6a622255c20022299a918395a8a140a6462f50888a58e5684c6011710ad458abd854e69318042a41ca1629a3a460850601c41a39628301035a41c55332f5243c888a58701290fa91accbca222a1c39a1c0baf62d5ab31420faa871a38702d5083ef303012298c19caba4a255b58c5aa0b9c82006709ca255c58a0b140559c2d6316a82ca25420600d32728956d508c5ac99180499c1162d52730a245019c116272830169ca255b580c0b10b0fc5847067221454ca0b1c047066c3f160852d42b3282c928800f54cad4b584683c839a24a1c0a0f21444e54c100458c19458395c4f214ad05cb9ca200458c559c80c0a94207).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSSS : treeOK treeRootSSSSS ([0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by rfl
private def treeRootSSSS : Tree := .branch 5 treeRootSSSST treeRootSSSSS
private theorem checkedRootSSSS : treeOK treeRootSSSS ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 5 treeRootSSSST treeRootSSSSS ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSSSST checkedRootSSSSS
private def treeRootSSS : Tree := .branch 4 treeRootSSST treeRootSSSS
private theorem checkedRootSSS : treeOK treeRootSSS ([0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 4 treeRootSSST treeRootSSSS ([0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSSST checkedRootSSSS
private def treeRootSS : Tree := .branch 3 treeRootSST treeRootSSS
private theorem checkedRootSS : treeOK treeRootSS ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 3 treeRootSST treeRootSSS ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSST checkedRootSSS
private def treeRootS : Tree := .branch 2 treeRootST treeRootSS
private theorem checkedRootS : treeOK treeRootS ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 2 treeRootST treeRootSS ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootST checkedRootSS
private def treeRoot : Tree := .branch 1 treeRootT treeRootS
private theorem checkedRoot : treeOK treeRoot (List.range 52) 12 = true := by
  exact joinChecks 1 treeRootT treeRootS (List.range 52) 12
    (by rfl) checkedRootT checkedRootS
private def Independent (S : Finset Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, edge a b = false
private def InPool (S : Finset Nat) (pool : List Nat) : Prop :=
  ∀ a ∈ S, a ∈ pool
private theorem independent_subset {S T : Finset Nat}
    (h : Independent S) (hst : T ⊆ S) : Independent T :=
  fun a ha b hb => h a (hst ha) b (hst hb)
private theorem erase_pool {S : Finset Nat} {pool : List Nat}
    (h : InPool S pool) (v : Nat) : InPool (S.erase v) (pool.erase v) := by
  intro w hw
  obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw
  exact (List.mem_erase_of_ne hne).mpr (h w hwS)
private theorem avoid_pool {S : Finset Nat} {pool : List Nat} {v : Nat}
    (h : InPool S pool) (hv : v ∉ S) : InPool S (pool.erase v) := by
  simpa only [Finset.erase_eq_of_notMem hv] using erase_pool h v
private theorem pair_cost {S : Finset Nat} {a b : Nat}
    (hS : Independent S) (hab : edge a b = true) :
    S.card ≤ ((S.erase a).erase b).card + 1 := by
  by_cases ha : a ∈ S
  · have hb : b ∉ S := by
      intro hb
      rw [hS a ha b hb] at hab
      contradiction
    have hb' : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    rw [Finset.erase_eq_of_notMem hb', Finset.card_erase_add_one ha] <;> exact le_rfl
  · rw [Finset.erase_eq_of_notMem ha]
    by_cases hb : b ∈ S
    · rw [Finset.card_erase_add_one hb] <;> exact le_rfl
    · rw [Finset.erase_eq_of_notMem hb]
      omega
private theorem matching_bound (matching : List (Nat × Nat)) :
    ∀ (pool : List Nat) (need : Nat) (S : Finset Nat),
      matchOK matching pool need = true → InPool S pool → Independent S →
      S.card < need := by
  induction matching with
  | nil =>
      intro pool need S hok hPool _
      have hlt : pool.length < need := by
        simpa only [matchOK, decide_eq_true_eq] using hok
      have hsub : S ⊆ pool.toFinset :=
        fun a ha => List.mem_toFinset.mpr (hPool a ha)
      exact (Finset.card_le_card hsub).trans_lt ((List.toFinset_card_le pool).trans_lt hlt)
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      intro pool need S hok hPool hS
      simp only [matchOK, pairOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hab, hpos⟩, hrest⟩ := hok
      have hsub : (S.erase a).erase b ⊆ S :=
        (Finset.erase_subset b (S.erase a)).trans (Finset.erase_subset a S)
      have hsmall := ih _ _ _ hrest (erase_pool (erase_pool hPool a) b)
        (independent_subset hS hsub)
      have hcost := pair_cost hS hab
      omega
private theorem tree_bound (tree : Tree) :
    ∀ (pool : List Nat) (need : Nat) (S : Finset Nat),
      treeOK tree pool need = true → InPool S pool → Independent S →
      S.card < need := by
  induction tree with
  | leaf pairs => exact matching_bound pairs
  | branch v take skip ihTake ihSkip =>
      intro pool need S hok hPool hS
      simp only [treeOK, pivotOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hpos⟩, htake, hskip⟩ := hok
      by_cases hv : v ∈ S
      · have hKept : InPool (S.erase v) (kept v pool) := by
          intro w hw
          apply List.mem_filter.mpr
          exact ⟨erase_pool hPool v w hw, by simp [hS v hv w (Finset.mem_of_mem_erase hw)]⟩
        have hb := ihTake _ _ _ htake hKept
          (independent_subset hS (Finset.erase_subset v S))
        have hc := Finset.card_erase_add_one hv
        omega
      · exact ihSkip _ _ _ hskip (avoid_pool hPool hv) hS
private theorem matrix_properties {a : Nat} (ha : a < 52) :
    edge a a = false ∧ ∀ b < 52, edge a b = edge b a := by
  have h := matrix_checked
  simp only [matrixOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hdiag, hsym⟩ := h a (List.mem_range.mpr ha)
  exact ⟨hdiag, fun b hb => hsym b (List.mem_range.mpr hb)⟩
private theorem no_triangle {a b c : Nat} (ha : a < 52) (hb : b < 52)
    (hab : edge a b = true) (hac : edge a c = true) (hbc : edge b c = true) : False := by
  have h := triangle_checked
  simp only [triangleOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) with hfalse | hzero
  · rw [hab] at hfalse
    contradiction
  · change (rows.getD a 0).testBit c = true at hac
    change (rows.getD b 0).testBit c = true at hbc
    have hbit : (rows.getD a 0 &&& rows.getD b 0).testBit c = true := by
      rw [Nat.testBit_and, hac, hbc] <;> rfl
    rw [hzero] at hbit
    simp at hbit
private def restrictedGraph (n : Nat) (hn : n ≤ 52) : SimpleGraph (Fin n) where
  Adj x y := edge x.val y.val = true
  symm := ⟨fun x y h =>
    ((matrix_properties (x.isLt.trans_le hn)).2 y.val (y.isLt.trans_le hn)).symm.trans h⟩
  loopless := ⟨fun x h => by
    have hdiag := (matrix_properties (x.isLt.trans_le hn)).1
    change edge x.val x.val = true at h
    rw [hdiag] at h
    contradiction⟩
private theorem restricted_triangle_free (n : Nat) (hn : n ≤ 52) :
    (restrictedGraph n hn).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, _, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact no_triangle (a.isLt.trans_le hn) (b.isLt.trans_le hn) hab hac hbc
private theorem restricted_independent_bound (n : Nat) (hn : n ≤ 52)
    {k : Nat} {S : Finset (Fin n)} (hS : (restrictedGraph n hn).IsNIndepSet k S) :
    k < 12 := by
  let T := S.image Fin.val
  have hPool : InPool T (List.range 52) := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_range.mpr (x.isLt.trans_le hn)
  have hT : Independent T := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    by_cases hxy : x = y
    · subst y
      exact (matrix_properties (x.isLt.trans_le hn)).1
    · have hno := hS.isIndepSet hx hy hxy
      cases he : edge x.val y.val
      · rfl
      · exact (hno he).elim
  have hcard : T.card = k :=
    (Finset.card_image_of_injective S Fin.val_injective).trans hS.card_eq
  rw [← hcard]
  exact tree_bound treeRoot _ _ _ checkedRoot hPool hT
private theorem H_le_eleven (n : Nat) (hn : n ≤ 52) : Erdos151.H n ≤ 11 := by
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · intro k hk
    obtain ⟨S, hS⟩ := hk (restrictedGraph n hn) (restricted_triangle_free n hn)
    have hlt := restricted_independent_bound n hn hS
    omega
end Ramsey151Witness
theorem r312_ge_53 : ∀ n, 12 ≤ Erdos151.H n → 53 ≤ n := by
  change ∀ n, 12 ≤ Erdos151.H n → 53 ≤ n
  intro n hn
  by_contra hsmall
  have h := Ramsey151Witness.H_le_eleven n (by omega)
  omega
end PartR53

namespace Part12
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false
theorem double_common {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Good C c)
    (del : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  obtain ⟨c,hc⟩ := del s(a,b) hab
  by_contra hno
  let d (e : Sym2 (Fin n)) := if e = s(a,b) then
    if hw : ∃ w, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false else c e
  apply bad
  refine ⟨d, fun t ht => ?_⟩
  by_cases h : a ∈ t ∧ b ∈ t
  · have hne : ¬ t ⊆ {a,b} := by
      intro hs
      have hle := card_le_card hs
      rw [ht.2,card_pair hab.ne] at hle
      omega
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
    have hwa : w ≠ a := fun h => hw' (by simp [h])
    have hwb : w ≠ b := fun h => hw' (by simp [h])
    have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw h.1 hwa, ht.1 hw h.2 hwb⟩
    have hex : ∃ w, C.Adj w a ∧ C.Adj w b := ⟨w,hcw⟩
    have heq : Classical.choose hex = w := by
      by_contra hn
      exact hno ⟨_,_,hn,(Classical.choose_spec hex).1,(Classical.choose_spec hex).2,hcw⟩
    have haw : s(a,w) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hwb hh.2
      · exact hab.ne hh.1
    have h1 : d s(a,w) = c s(a,w) := by simp [d,haw]
    have h2 : d s(a,b) = !(c s(a,w)) := by simp [d,hex,heq]
    cases hcol : c s(a,w) with
    | false => exact ⟨⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩,⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩⟩
    | true => exact ⟨⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩,⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩⟩
  · have hdif {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h ⟨hx,hy⟩
      · exact h ⟨hy,hx⟩
    have hs : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
      refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
      exact hdif hx hy
    obtain ⟨⟨i,hi,j,hj,hij,hij'⟩,⟨k,hk,l,hl,hkl,hkl'⟩⟩ := hc t hs
    exact ⟨⟨i,hi,j,hj,hij,by simpa [d,hdif hi hj] using hij'⟩,
      ⟨k,hk,l,hl,hkl,by simpa [d,hdif hk hl] using hkl'⟩⟩
end FullNeighborhood
namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical
def Bare {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
def Good {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
   ∀ a ∈ U, ∀ b ∈ U, ¬ Bare G a b
noncomputable def pivot {V : Type*} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
  classical exact G.Adj x s ∧ Good G (insert x (S.erase s))
noncomputable def cost {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
  classical exact (S.filter (G.Adj x)).card + (S.filter (Bare G x)).card
end Clique151Pivot
open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))
private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]
private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb
lemma good_iff_free {V : Type*} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V) :
    Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
  classical
  rw [free_iff_no_tri_no_lone hg]
  simp only [Good, Bare, not_and, not_not]
lemma good_neighborhood {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (v : Fin n) : Good G (G.neighborFinset v) :=
  (good_iff_free hg _).mpr (free_of_neighbor_subset (fun w ha => (G.mem_neighborFinset v w).mp ha))
end Clique151Pivot
open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
private lemma bare_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
private lemma good_insert_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
    Good G (insert x R) ↔ Good G R ∧ (∀ a ∈ R, ¬ Bare G x a) ∧
      (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
  constructor
  · rintro ⟨ht,hb⟩
    have hs := subset_insert x R
    exact ⟨⟨fun a ha b hB c hc => ht a (hs ha) b (hs hB) c (hs hc),
      fun a ha b hB => hb a (hs ha) b (hs hB)⟩,
      fun a ha => hb x (mem_insert_self ..) a (hs ha),
      fun a ha b hB hxa hxb hab => ht x (mem_insert_self ..) a (hs ha) b (hs hB) ⟨hxa,hxb,hab⟩⟩
  · rintro ⟨⟨ht,hb⟩,hn,hi⟩
    constructor
    · intro a ha b hB c hc ⟨hab,hac,hbc⟩
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin <;>
        rcases mem_insert.mp hc with rfl|hCin
      all_goals first
        | exact hab.ne rfl
        | exact hac.ne rfl
        | exact hbc.ne rfl
        | exact hi _ hBin _ hCin hab hac hbc
        | exact hi _ hAin _ hCin hab.symm hbc hac
        | exact hi _ hAin _ hBin hac.symm hbc.symm hab
        | exact ht _ hAin _ hBin _ hCin ⟨hab,hac,hbc⟩
    · intro a ha b hB h
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin
      · exact h.1.ne rfl
      · exact hn _ hBin h
      · exact hn _ hAin (bare_symm h)
      · exact hb _ hAin _ hBin h
private lemma good_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
    (hx : Good G (insert x R)) (hy : Good G (insert y R))
    (hb : ¬Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    Good G (insert x (insert y R)) := by
  obtain ⟨_, hn, hi⟩ := (good_insert_iff ..).mp hx
  refine (good_insert_iff ..).mpr ⟨hy,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|hAin
    · exact hb
    · exact hn _ hAin
  · intro a ha b hb' hxa hxb hab
    rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hb' with rfl|hb'
    · exact hab.ne rfl
    · exact ht _ hb' hxa hxb hab
    · exact ht _ hAin hxb hxa hab.symm
    · exact hi _ hAin _ hb' hxa hxb hab
private lemma not_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S) :
    ¬Good G (insert x (insert y (S.erase s))) := by
  intro hg
  have h1 : x ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hx
  have h2 : y ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy
  have h := hm _ hg
  rw [card_insert_of_notMem (by simpa [hne] using h1),card_insert_of_notMem h2,card_erase_of_mem hs] at h
  omega
lemma co_pivot_adj {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) : G.Adj x y := by
  classical
  by_contra h
  exact not_pair G hd hm hx hy hne hs
    (good_pair G _ x y px.2 py.2 (fun hb => h hb.1) (fun _ _ ha => (h ha).elim))
lemma co_pivot_link {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) :
    ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra! h
  exact not_pair G hd hm hx hy hne hs (good_pair G _ x y px.2 py.2
    (fun hb => hb.2 ⟨s, px.1.symm, py.1.symm⟩) (fun z hz _ => h z hz))
lemma fiber_cap {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {s : V} (hs : s∈S) : (X.filter (pivot G S · s)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T,hsub,hT⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  have ha := mem_filter.mp (hsub (show a ∈ ({a,b,c} : Finset V) by simp))
  have hb := mem_filter.mp (hsub (show b ∈ ({a,b,c} : Finset V) by simp))
  have hc := mem_filter.mp (hsub (show c ∈ ({a,b,c} : Finset V) by simp))
  exact not_four_clique hg ha.2.1.symm hb.2.1.symm hc.2.1.symm
    (co_pivot_adj G hd hm ha.1 hb.1 hab hs ha.2 hb.2)
    (co_pivot_adj G hd hm ha.1 hc.1 hac hs ha.2 hc.2)
    (co_pivot_adj G hd hm hb.1 hc.1 hbc hs hb.2 hc.2)
lemma fiber_exclusive {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x s : V} (hx : x∈X) (hc : cost G S x = 2) (hs : s∈S)
    (px : pivot G S x s) : (X.filter (pivot G S · s)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  suffices h : ∀ y ∈ X.filter (pivot G S · s), y = x by
    exact fun a ha b hb => (h a ha).trans (h b hb).symm
  intro y hy
  by_contra hne
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  have hxy := co_pivot_adj G hd hm hx hy (Ne.symm hne) hs px py
  obtain ⟨z,hz,hxz,hyz⟩ := co_pivot_link G hd hm hx hy (Ne.symm hne) hs px py
  have hzs := ne_of_mem_erase hz
  have hzn := mem_of_mem_erase hz
  have hno : ¬ G.Adj s z := fun hsz => not_four_clique hg hxy px.1 hxz py.1 hyz hsz
  let T := S.filter (G.Adj x)
  have hsub : ({s,z} : Finset V) ⊆ T := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨hs,px.1⟩
    · exact mem_filter.mpr ⟨hzn,hxz⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hzs)] at h2
  change T.card + (S.filter (Bare G x)).card = 2 at hc
  have hcT : T = {s,z} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm hzs)]; omega)).symm
  have hb0 : S.filter (Bare G x) = ∅ := card_eq_zero.mp (by omega)
  have hgood : Good G (insert x S) := by
    apply (good_insert_iff ..).mpr
    refine ⟨hS,?_,?_⟩
    · intro a ha hba
      have hmem : a ∈ S.filter (Bare G x) := mem_filter.mpr ⟨ha,hba⟩
      simpa [hb0] using hmem
    · intro a ha b hb hxa hxb hab
      have haT : a ∈ T := mem_filter.mpr ⟨ha,hxa⟩
      have hbT : b ∈ T := mem_filter.mpr ⟨hb,hxb⟩
      rw [hcT] at haT hbT
      simp only [mem_insert,mem_singleton] at haT hbT
      rcases haT with rfl|rfl <;> rcases hbT with rfl|rfl
      all_goals first | exact hab.ne rfl | exact hno hab | exact hno hab.symm
  have h := hm _ hgood
  rw [card_insert_of_notMem (fun hxS => disjoint_left.mp hd hxS hx)] at h
  omega
end Clique151Pivot
namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x : V}
private theorem low_bare_symm {a b : V} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
private theorem low_good_insert (hS : Good G S)
    (hB : ∀ a ∈ S, ¬ Bare G x a)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    Good G (insert x S) := by
  classical
  constructor
  · intro a ha b hb c hc ⟨hab,hac,hbc⟩
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl hab
      rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hac
      exact hT _ hbS _ hcS hab hac hbc
    rcases mem_insert.mp hb with rfl|hbS
    · rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hbc
      exact hT _ haS _ hcS hab.symm hbc hac
    rcases mem_insert.mp hc with rfl|hcS
    · exact hT _ haS _ hbS hac.symm hbc.symm hab
    exact hS.1 _ haS _ hbS _ hcS ⟨hab,hac,hbc⟩
  · intro a ha b hb h
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl h.1
      exact hB _ hbS h
    rcases mem_insert.mp hb with rfl|hbS
    · exact hB _ haS (low_bare_symm h)
    exact hS.2 _ haS _ hbS h
private theorem low_pivot (hS : Good G S) {s : V} (hadj : G.Adj x s)
    (hB : ∀ a ∈ S, Bare G x a → a = s)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s) :
    pivot G S x s := by
  classical
  refine ⟨hadj, low_good_insert ?_ ?_ ?_⟩
  · exact ⟨fun _ ha _ hb _ hc => hS.1 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc),
      fun _ ha _ hb => hS.2 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)⟩
  · exact fun a ha hh => (mem_erase.mp ha).1 (hB _ (mem_of_mem_erase ha) hh)
  · intro a ha b hb hxa hxb hab
    exact (hT _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) hxa hxb hab).elim (mem_erase.mp ha).1 (mem_erase.mp hb).1
theorem low_and_cover (hS : Good G S) (hfail : ¬ Good G (insert x S)) :
    2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
  classical
  let N := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  have nmem {a} : a ∈ N ↔ a ∈ S ∧ G.Adj x a := mem_filter
  have bmem {a} : a ∈ B ↔ a ∈ S ∧ Bare G x a := mem_filter
  have sub : B ⊆ N := fun a ha => nmem.mpr ⟨(bmem.mp ha).1,(bmem.mp ha).2.1⟩
  have subcard := card_le_card sub
  change 2 ≤ N.card+B.card ∧ (_ → _)
  change 2 ≤ N.card+B.card ∧ (N.card+B.card ≤ 3 → _)
  by_cases hB : B.Nonempty
  · obtain ⟨s,hs⟩ := hB
    have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
    refine ⟨by omega, fun hh => ?_⟩
    have buniq := card_le_one.mp (show B.card ≤ 1 by omega)
    refine ⟨s,(bmem.mp hs).1, low_pivot hS (bmem.mp hs).2.1 (fun a ha hb => buniq _ (bmem.mpr ⟨ha,hb⟩) _ hs) ?_⟩
    have hsz := card_erase_of_mem (sub hs)
    have uniq := card_le_one.mp (show (N.erase s).card ≤ 1 by omega)
    intro a ha b hb hxa hxb hab
    by_contra! hn
    exact hab.ne (uniq _ (mem_erase.mpr ⟨hn.1,nmem.mpr ⟨ha,hxa⟩⟩) _
      (mem_erase.mpr ⟨hn.2,nmem.mpr ⟨hb,hxb⟩⟩))
  · have nb : ∀ a ∈ S, ¬ Bare G x a := fun a ha hb => hB ⟨a,bmem.mpr ⟨ha,hb⟩⟩
    have ex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b := by
      by_contra! h
      exact hfail (low_good_insert hS nb fun a ha b hb hxa hxb => h a (nmem.mpr ⟨ha,hxa⟩) b (nmem.mpr ⟨hb,hxb⟩))
    obtain ⟨a,ha,b,hb,hab⟩ := ex
    have hcard : 1 < N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    refine ⟨by omega, fun hh => ?_⟩
    have aS := (nmem.mp ha).1
    have bS := (nmem.mp hb).1
    have mk {s : V} (hs : s ∈ N)
        (h : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = s ∨ j = s) : ∃ z ∈ S, pivot G S x z :=
      ⟨s,(nmem.mp hs).1, low_pivot hS (nmem.mp hs).2 (fun i hi hh => (nb i hi hh).elim)
         (fun i hi j hj hxi hxj hij => h i (nmem.mpr ⟨hi,hxi⟩) j (nmem.mpr ⟨hj,hxj⟩) hij)⟩
    by_cases good : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = a ∨ j = a
    · exact mk ha good
    push Not at good
    obtain ⟨i,hi,j,hj,hij,hia,hja⟩ := good
    by_cases hit : ∀ u ∈ N, ∀ w ∈ N, G.Adj u w → u=b ∨ w=b
    · exact mk hb hit
    push Not at hit
    obtain ⟨u,hu,w,hw,huw,hub,hwb⟩ := hit
    have iz : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
      have ac := card_erase_of_mem ha
      have bc := card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm,hb⟩ : b ∈ N.erase a)
      have unq := card_le_one.mp (show ((N.erase a).erase b).card ≤ 1 by omega)
      by_cases h : i=b
      · subst i; exact ⟨j,hj,hja,hij.ne.symm,hij⟩
      · have h' : j=b := by
          by_contra hn
          exact hij.ne (unq _ (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩) _
            (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hja,hj⟩⟩))
        subst j; exact ⟨i,hi,hia,h,hij.symm⟩
    obtain ⟨c,hc,hca,hcb,hbc⟩ := iz
    have eq3 : N = {a,b,c} := by
      refine (eq_of_subset_of_card_le (s := {a,b,c}) (t := N) ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hc
      · simpa [hab.ne,hca.symm,hcb.symm] using (show N.card ≤ 3 by omega)
    have hu' : u=a ∨ u=c := by simpa [eq3,hub] using hu
    have hw' : w=a ∨ w=c := by simpa [eq3,hwb] using hw
    have hac : G.Adj a c := by
      rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
      · exact (G.irrefl huw).elim
      · exact huw
      · exact huw.symm
      · exact (G.irrefl huw).elim
    exact (hS.1 a aS b bS c (nmem.mp hc).1 ⟨hab,hac,hbc⟩).elim
end Clique151Pivot
open Finset
open scoped Classical
namespace Erdos151Pivot
theorem pivot_count {V : Type*} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
    (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
    (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
      (X.filter fun y => can y s).card ≤ 1) :
    4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
  classical
  let w (x : V) := 4 - cost x
  have row (x) (hx : x ∈ X) : w x ≤ ∑ s ∈ S, if can x s then w x else 0 := by
    by_cases h : cost x ≤ 3
    · obtain ⟨s, hs, hu⟩ := cover x hx h
      have z := Finset.single_le_sum (f := fun s => if can x s then w x else 0)
        (fun a (_ : a ∈ S) => Nat.zero_le _) hs
      simpa [hu] using z
    · dsimp [w]; omega
  have col (s) (hs : s ∈ S) : (∑ x ∈ X, if can x s then w x else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    let F := X.filter fun x => can x s
    by_cases h : ∃ x ∈ F, cost x = 2
    · obtain ⟨x,hx,hc⟩ := h
      have xmem := Finset.mem_filter.mp hx
      have cap := exclusive x xmem.1 hc s hs xmem.2
      have eq : F = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
        (by simpa [F] using cap)).symm
      change (∑ y ∈ F, w y) ≤ _
      simp [eq,w,hc]
    · push Not at h
      have lim : ∀ x ∈ F, w x ≤ 1 := by
        intro x hx
        have l := low x (Finset.mem_filter.mp hx).1
        have k := h x hx
        dsimp [w]; omega
      change (∑ x ∈ F, w x) ≤ _
      calc
        _ ≤ ∑ _x ∈ F, 1 := Finset.sum_le_sum lim
        _ ≤ 2 := by simpa [F] using capacity s hs
  have hw : (∑ x ∈ X, w x) ≤ 2 * S.card := by
    calc
      _ ≤ ∑ x ∈ X, ∑ s ∈ S, if can x s then w x else 0 := Finset.sum_le_sum row
      _ = ∑ s ∈ S, ∑ x ∈ X, if can x s then w x else 0 := Finset.sum_comm
      _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum col
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ _x ∈ X, 4) ≤ ∑ x ∈ X, (w x + cost x) := by
    apply Finset.sum_le_sum; intro x _; dsimp [w]; omega
  simp only [Finset.sum_add_distrib,Finset.sum_const, Nat.nsmul_eq_mul] at total
  omega
end Erdos151Pivot
open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
theorem neighborhood_cost_lower_general {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
    (v : Fin n) (hv : G.degree v = d) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  have hc : S.card = d := by simpa [S] using hv
  have hs_neighborhood := good_neighborhood G hg v
  have hd : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    intro a ha hX
    exact mem_compl.mp hX (mem_insert_of_mem ha)
  have hm : ∀ U, Good G U → U.card ≤ S.card := by
    intro U hU
    rw [hc]
    exact hno U ((good_iff_free hg U).mp hU)
  have hlow (x : Fin n) (h : x ∈ X) :
      2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
    apply low_and_cover hs_neighborhood
    intro hh
    have hu := hm _ hh
    have hn : x ∉ S := fun hs => Finset.disjoint_left.mp hd hs h
    have large (U : Finset (Fin n)) (hU : ∀ a, a ∈ U ↔ a = x ∨ a ∈ S) : S.card < U.card := by
      have eqU : U = insert x S := by ext a; exact (hU a).trans mem_insert.symm
      rw [eqU,card_insert_of_notMem hn]
      omega
    exact (not_lt_of_ge hu) (large _ (fun a => @Finset.mem_insert (Fin n) (fun u w => Classical.propDecidable (u = w)) S a x))
  have h := Erdos151Pivot.pivot_count S X (cost G S) (pivot G S)
    (fun x h => (hlow x h).1)
    (fun x h => (hlow x h).2)
    (fun s hs => fiber_cap G hg hd hm hs)
    (fun x hx h s hs p => fiber_exclusive G hg hs_neighborhood hd hm hx h hs p)
  have hcost (x : Fin n) : cost G S x =
      (S.filter (G.Adj x)).card + (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card := by
    unfold cost
    apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext s <;> simp only [Finset.mem_filter,Bare]
  rw [hc] at h
  simpa only [hcost] using h
theorem neighborhood_cost_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (hv : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 22 + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) :=
  neighborhood_cost_lower_general G hg hno v hv
end Clique151Pivot
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
theorem cost_upper_loss {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220 := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hs : S.card = 11 := (G.card_neighborFinset_eq_degree v).trans hd
  have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
  have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
  have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
  have hmax (u : Fin n) (hu : u ∈ S) :
      (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
    let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
    have hsub : insert v U ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
      · rcases mem_union.mp hx with hx | hx <;>
          exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have hvS : v ∉ S := by simp [S]
    have hvU : v ∉ U := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hvX (mem_filter.mp h).1
      · exact hvS (mem_filter.mp h).1
    have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
    have h := card_le_card hsub
    rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
        G.card_neighborFinset_eq_degree] at h
    have := hdeg u
    omega
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 20 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 11 then 2 else 0) ≤ 13 := by
    have hvu := (C.mem_neighborFinset _ _).mp hu
    have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
      apply Finset.disjoint_left.mpr
      intro x hxu hx
      obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
      exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
    have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
    have hcount' := card_le_card hsub'
    rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
    have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
    have := hcore u hpos
    have := hdeg u
    have := hmax u (hTS hu)
    dsimp [f]
    split_ifs <;> omega
  rw [←sum_sdiff hTS]
  have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
  have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
  have twocount : (∑ u ∈ T, if G.degree u < 11 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 11).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,twocount] at h1
  have htc := card_le_card hTS
  simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
  change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 11).card ≤ 220
  omega
end FullNeighborhood
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
theorem weak_core_profile {n : ℕ} (hn : 53 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card
    C.degree v = 8 ∧
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3 := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
    have hw : w ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
    have hz : z ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
    exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
  have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
    calc
      2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
      _ ≤ _ := sum_le_sum hmin
  have hcard : X.card = n-12 := by
    simp [X,card_compl,S,hd]
    omega
  have hl := Clique151Pivot.neighborhood_cost_lower G hg hno v hd
  have hh := cost_upper_loss G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 11)).card
  change 4*X.card ≤ 22+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 220 at hh
  have hc := hcore v hv
  have h8 : C.degree v = 8 := by omega
  change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3
  exact ⟨h8, by omega, by omega⟩
end FullNeighborhood
open Finset
open scoped BigOperators Classical
noncomputable section
private lemma localRank_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)
theorem OMA.restricted_row_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  classical
  let U := univ.filter (fun t => ¬ Disjoint (row t) S)
  let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
  let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, weight f i
      map_add' := by
        intro f g
        ext t
        change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h]
      map_smul' := by
        intro r f
        ext t
        change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, weight z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he' (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨i,hi,hzi⟩ := h0
      have his : i ∈ S := by by_contra hn; simp [weight,hn] at hzi
      have ht : t ∈ U := mem_filter.mpr ⟨mem_univ _, fun h => disjoint_left.mp h hi his⟩
      have hsum : ∑ x ∈ row t, weight z x = 0 := congrFun hz ⟨t,ht⟩
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := localRank_both_signs (row t) (weight z) hsum ⟨i,hi,hzi⟩
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj
open Finset SimpleGraph
open scoped Classical
noncomputable section
def OMA.TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n))
abbrev CE := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
abbrev CT := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
def pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
def row (t : CT C) : Finset (CE C) := (pairs t.val).subtype (· ∈ C.edgeFinset)
lemma hmem_pairs {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by simp [pairs, and_assoc]
lemma hpairs_edge (t : CT C) {e : Sym2 (Fin n)} (he : e ∈ pairs t.val) : e ∈ C.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
    have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
    exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
lemma harrow (h : ¬ OMA.TriangleEdgeColorable C) :
    ¬ ∃ c : CE C → Bool, ∀ t : CT C,
       (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  rintro ⟨c, hc⟩
  apply h
  refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
  let t' : CT C := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
  obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
  have hep : e ∈ pairs t := Finset.mem_subtype.mp her
  have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
  constructor
  · induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
      exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
  · induction f using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
      exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
lemma deletion (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) :
    ∀ e : CE C, ∃ c : CE C → Bool, ∀ t : CT C, e ∉ row C t →
      (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  intro e
  obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
  refine ⟨fun x => c x.val, fun t hnot => ?_⟩
  have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
  have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
    refine ⟨?_, ht3.2⟩
    intro a ha b hb hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
    intro heq
    change s(a, b) = e.val at heq
    apply hnot
    refine Finset.mem_subtype.mpr ?_
    rw [← heq]
    exact hmem_pairs.mpr ⟨ha, hb, hab⟩
  obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
  have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
  have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
  exact ⟨⟨⟨s(a, b), hpairs_edge C t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
         ⟨⟨s(a', b'), hpairs_edge C t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
def selected (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
def selSub (A : Finset (Fin n)) : Finset (CE C) := (selected C A).subtype (· ∈ C.edgeFinset)
lemma selCard (A : Finset (Fin n)) : (selSub C A).card = (selected C A).card := by
  classical
  have hs : ∀ e ∈ selected C A, e ∈ C.edgeFinset := fun _ he => (mem_filter.mp he).1
  calc
    (selSub C A).card = ((selected C A).filter (· ∈ C.edgeFinset)).card := card_subtype _ _
    _ = _ := congrArg Finset.card (filter_eq_self.mpr hs)
def trHit (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
lemma mapHitFrom (A : Finset (Fin n)) (u : CT C) (hn : ¬ Disjoint (row C u) (selSub C A)) : u.val ∈ trHit C A := by
  classical
  obtain ⟨e,her,hes⟩ := Finset.not_disjoint_iff.mp hn
  have he0 : e.val ∈ selected C A := mem_subtype.mp hes
  have hx : ∃ a ∈ A, a ∈ e.val := (mem_filter.mp he0).2
  obtain ⟨a,haA,hae⟩ := hx
  have hep : e.val ∈ pairs u.val := mem_subtype.mp her
  have hep' : e.val ∈ u.val.sym2 := (mem_filter.mp hep).1
  have hat : a ∈ u.val := Finset.mem_sym2_iff.mp hep' a hae
  exact Finset.mem_filter.mpr ⟨u.property, fun hd => disjoint_left.mp hd hat haA⟩
end Clique151Rank
theorem OMA.restricted_row_density_mapped {E T Z : Type*} [Fintype E] [Fintype T]
    (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
       (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
    (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
  classical
  apply (OMA.restricted_row_density row hram hmin S).trans
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact hm t (Finset.mem_filter.mp ht).2
  · exact hf.injOn
open Clique151Rank
theorem OMA.ramsey_core_incident_triangle_count {n : ℕ} (C : SimpleGraph (Fin n))
    (hramC : ¬ OMA.TriangleEdgeColorable C)
    (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) :
    (selected C A).card ≤ (trHit C A).card := by
  classical
  apply (selCard C A).symm.le.trans
  exact @OMA.restricted_row_density_mapped (CE C) (CT C) (Finset (Fin n))
    (Finset.Subtype.fintype C.edgeFinset) (Finset.Subtype.fintype (C.cliqueFinset 3))
    (row C) (harrow C hramC) (deletion C hdelE) (selSub C A) (trHit C A)
    Subtype.val Subtype.val_injective (mapHitFrom C A)
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank
def endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
  A.filter (fun a => a ∈ e)
def crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (selected C A).filter (fun e => (endsIn A e).card = 1)
def triangleType {n : ℕ} (A t : Finset (Fin n)) :=
  A.filter (fun a => a ∈ t)
def typeTwo {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (trHit C A).filter (fun t => (triangleType A t).card = 2)
private lemma card_plus_deficit {T : Type*} (D : Finset T) (f : T → ℕ) (k : ℕ)
    (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
    (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hm := h i (mem_insert_self _ _)
    have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
    have hsum := ih hh
    have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
    rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega
private lemma sum_incidence {V T : Type*} (A : Finset V) (D : Finset T)
    (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
    (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
theorem selected_edge_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, C.degree a) + (crossEdges C A).card = 2*(selected C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      C.degree a = ((selected C A).filter (fun e => a ∈ e)).card := by
    rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
    apply congrArg Finset.card
    ext e
    simp only [selected,mem_filter]
    constructor
    · intro ⟨he, hae⟩
      exact ⟨⟨he, a, ha, hae⟩, hae⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (selected C A) (fun a e => a ∈ e)]
  apply card_plus_deficit (selected C A) (fun e => (endsIn A e).card) 1
  intro e he
  obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
  have pos : 0 < (endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
  have sub : endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
  have hb := card_le_card sub
  rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
  omega
theorem selected_triangle_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (atleastTwo : ∀ t ∈ trHit C A, 2 ≤ (triangleType A t).card) :
    (∑ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card) + (typeTwo C A).card
      = 3*(trHit C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card =
        ((trHit C A).filter (fun t => a ∈ t)).card := by
    apply congrArg Finset.card
    ext t
    simp only [trHit, mem_filter]
    constructor
    · intro ⟨ht,hat⟩
      exact ⟨⟨ht, fun hd => disjoint_left.mp hd hat ha⟩,hat⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (trHit C A) (fun a t => a ∈ t)]
  apply card_plus_deficit (trHit C A) (fun t => (triangleType A t).card) 2
  intro t ht
  have hlow := atleastTwo t ht
  have hcard := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
  have hsub : triangleType A t ⊆ t := fun _ h => (mem_filter.mp h).2
  have hb := card_le_card hsub
  omega
end Clique151Rank
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
private lemma ends_of_edge {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
    (endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  classical
  by_cases hb : b ∈ A
  · have heq : endsIn A s(a,b) = {a,b} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
    simp [heq,hb,hab]
  · have heq : endsIn A s(a,b) = {a} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
      exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
        fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
    simp [heq,hb]
private lemma vertex_cross_card (a : Fin n) (ha : a ∈ A) :
    ((C.neighborFinset a).filter (· ∉ A)).card =
      ((crossEdges C A).filter (fun e => a ∈ e)).card := by
  classical
  let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
  have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
      (crossEdges C A).filter (fun e => a ∈ e) := by
    ext e
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
      obtain ⟨hnb,hba⟩ := mem_filter.mp hb
      have hab := (C.mem_neighborFinset a b).mp hnb
      have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
      have hs : s(a,b) ∈ selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (endsIn A s(a,b)).card = 1; rw [ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
    · intro h
      obtain ⟨hcross,hae⟩ := mem_filter.mp h
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
      obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
      have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
      have hb : b ∉ A := by intro hbin; simp [ends_of_edge A ha hab.ne,hbin] at hcard
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card eqs)
theorem crossing_sum_identity :
    (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (crossEdges C A).card := by
  classical
  calc
    _ = ∑ a ∈ A, ((crossEdges C A).filter (fun e => a ∈ e)).card :=
      sum_congr rfl (vertex_cross_card C A)
    _ = ∑ e ∈ crossEdges C A, (endsIn A e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
    _ = ∑ _e ∈ crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
    _ = _ := by simp
end Clique151Rank
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank
theorem local_low_pairs {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
      (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
    ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun t => t.erase a)
  · intro t h
    obtain ⟨ht,hcount⟩ := Finset.mem_filter.mp h
    obtain ⟨htri,hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨hcl,hcard⟩ := C.mem_cliqueFinset_iff.mp htri
    have htwo : (t.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hat,hcard]
    have hsub : t.filter (· ∉ A) ⊆ t.erase a := by
      intro x hx
      obtain ⟨hxt,hxA⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha),hxt⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Finset.mem_powersetCard.mpr ⟨?_,htwo⟩
    intro x hx
    obtain ⟨hxa,hxt⟩ := Finset.mem_erase.mp hx
    have hxf : x ∈ t.filter (· ∉ A) := by rw [heq]; exact hx
    have hxA := (Finset.mem_filter.mp hxf).2
    exact Finset.mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (hcl hat hxt hxa.symm),hxA⟩
  · intro t ht u hu htu
    apply Finset.erase_injOn' a _ _ htu
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
end Clique151Rank
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank
theorem high_spokes_bound {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
    (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let H := (C.neighborFinset a).filter (fun u => u ∈ A)
  let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
  have hcH : H.card + r = 8 := by
    simpa [H, r, hc] using
      (card_filter_add_card_filter_not (s := C.neighborFinset a) (fun u => u ∈ A))
  have hs (u : Fin n) (hu : u ∈ H) : 2 ≤ (T.filter (fun t => u ∈ t)).card := by
    have h : C.Adj a u := (C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1
    obtain ⟨w,z,hwz,hw1,hw2,hz1,hz2⟩ := htri u h
    have he (x : Fin n) (hx1 : C.Adj x a) (hx2 : C.Adj x u) :
        ({a,u,x} : Finset (Fin n)) ∈ T.filter (fun t => u ∈ t) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_,by simp⟩,by simp⟩
      exact C.is3Clique_triple_iff.mpr ⟨h,hx1.symm,hx2.symm⟩
    refine one_lt_card.mpr ⟨_,he w hw1 hw2,_,he z hz1 hz2,?_⟩
    intro heq
    have hh : w ∈ ({a,u,z} : Finset (Fin n)) := heq ▸ (by simp : w ∈ ({a,u,w} : Finset (Fin n)))
    simpa [hw1.ne,hw2.ne,hwz] using hh
  have heach (t : Finset (Fin n)) (ht : t ∈ T) :
      (t.filter (fun u => u ∉ A)).card + (H.filter (fun u => u ∈ t)).card = 2 := by
    have hat := (mem_filter.mp ht).2
    have hct := C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1
    have hlow : t.filter (fun u => u ∉ A) = (t.erase a).filter (fun u => u ∉ A) := by
      ext u
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hut,huA⟩
        exact ⟨⟨fun he => huA (he ▸ ha),hut⟩,huA⟩
      · exact fun h => ⟨h.1.2,h.2⟩
    have hhigh : H.filter (fun u => u ∈ t) = (t.erase a).filter (fun u => u ∈ A) := by
      ext u
      simp only [H,mem_filter,mem_erase,C.mem_neighborFinset]
      constructor
      · exact fun ⟨⟨hau,huA⟩,hut⟩ => ⟨⟨hau.ne.symm,hut⟩,huA⟩
      · exact fun ⟨⟨hua,hut⟩,huA⟩ => ⟨⟨hct.1 hat hut hua.symm,huA⟩,hut⟩
    rw [hlow,hhigh,Nat.add_comm,card_filter_add_card_filter_not,card_erase_of_mem hat,hct.2]
  have hdouble : (∑ u ∈ H, (T.filter (fun t => u ∈ t)).card) =
      ∑ t ∈ T, (H.filter (fun u => u ∈ t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
  have hsum := sum_le_sum hs
  rw [hdouble] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  have heq := sum_congr rfl heach
  rw [sum_add_distrib] at heq
  simp only [sum_const, smul_eq_mul] at heq
  change (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card
  omega
end Clique151Rank
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank
def triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
  2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)
theorem local_weight_sum {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
    (∑ t ∈ T, triangleWeight A t) =
      2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
      2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  classical
  simp only [triangleWeight,sum_add_distrib]
  rw [←sum_filter]
  simp [Nat.mul_comm]
theorem global_weight_sum {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
      6*(trHit C A).card := by
  classical
  have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
      (trHit C A).filter (fun t => a ∈ t) := by
    ext t
    simp only [trHit,mem_filter]
    exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have dbl : (∑ a ∈ A, ∑ t ∈ (trHit C A).filter (fun t => a ∈ t), triangleWeight A t) =
       ∑ t ∈ trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), triangleWeight A t :=
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
      (fun _ t => triangleWeight A t)
  calc
    _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
    _ = _ := dbl
    _ = ∑ _t ∈ trHit C A, 6 := by
      apply sum_congr rfl
      intro t ht
      have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
      obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
      have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
      have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
      rw [commute,hc] at ksum
      have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
      rcases kcases with hk|hk|hk
      · have hi : (A.filter (· ∈ t)).card = 3 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 2 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 1 := by omega
        simp [triangleWeight,hk,hi]
    _ = _ := by simp [Nat.mul_comm]
theorem local_weight_numeric {e r g h : ℕ}
    (total : e+r ≤ 11) (minimum : 8 ≤ e) (high : g+2*(8-r) ≤ 2*e)
    (pairs : h ≤ r.choose 2) (emptyLow : r=0 → g=0) : 2*e+g+2*h+1 ≤ 24+3*r := by
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at pairs emptyLow <;> omega
theorem weighted_rank_conflict {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) + 1
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) : False := by
  classical
  have pos := card_pos.mpr hne
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  have L := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega
end Clique151Rank
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank
theorem weighted_core_contradiction {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (tri : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 11)
    (two : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) : False := by
  classical
  apply weighted_rank_conflict C A hram hdel hne deg
  intro a ha
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let B := (C.neighborFinset a).filter (· ∉ A)
  change (∑ t ∈ T, triangleWeight A t) + 1 ≤ 24+3*B.card
  rw [local_weight_sum]
  apply local_weight_numeric (tri a ha) _ (high_spokes_bound C A a ha (deg a ha) (two a))
    (local_low_pairs C A a ha)
  · intro hB
    change B.card = 0 at hB
    apply sum_eq_zero
    intro t ht
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro u hu hnot
    obtain ⟨htC,hat⟩ := mem_filter.mp ht
    have cl := C.mem_cliqueFinset_iff.mp htC
    have au : a ≠ u := fun heq => hnot (heq ▸ ha)
    have hmem : u ∈ B := mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (cl.1 hat hu au),hnot⟩
    exact Finset.notMem_empty u (card_eq_zero.mp hB ▸ hmem)
  · have mi := high_spokes_bound C univ a (mem_univ _) (deg a ha) (two a)
    dsimp only at mi
    simp only [mem_univ, not_true_eq_false, filter_false,card_empty,sum_const_zero,Nat.sub_zero,
      Nat.reduceMul,zero_add] at mi
    change 8 ≤ T.card
    change 16 ≤ 2*T.card at mi
    omega
end Clique151Rank
namespace FullNeighborhood.Case53Support
def H1 : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)
private theorem certified_link7 : H1 := by
  classical
  intro k L hk ht c hc
  let g : Fin 7 → Fin 7 → Bool := fun a b =>
    if ha : a.val < k then
      if hb : b.val < k then decide (L.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) else false
    else false
  let red : Fin 7 → Fin 7 → Bool := fun a b =>
    if ha : a.val < k then
      if hb : b.val < k then c ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
    else false
  have htf : ∀ a b c' : Fin 7, a < b → b < c' → g a b = true → g a c' = true →
      g b c' = true → False := by
    intro a b c' hab hbc h1 h2 h3
    by_cases ha : a.val < k
    · by_cases hb : b.val < k
      · by_cases hc' : c'.val < k
        · simp only [g, dif_pos ha, dif_pos hb, dif_pos hc', decide_eq_true_eq] at h1 h2 h3
          exact ht {⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c'.val, hc'⟩} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
        · simp [g, dif_pos ha, dif_neg hc'] at h2
      · simp [g, dif_pos ha, dif_neg hb] at h1
    · simp [g, dif_neg ha] at h1
  obtain ⟨col, hcol⟩ := Part9to11.Erdos151Local.Link7.link_extension g red htf
  refine ⟨fun i => col ⟨i.val, by omega⟩, ?_⟩
  intro x y hxy hbad
  rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
  · have h1 : g ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = true := by
      simp [g, x.isLt, y.isLt, hxy]
    have h2 := hcol ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hlt h1
    simp only [red, x.isLt, y.isLt, ↓reduceDIte] at h2
    exact h2 ⟨hbad.1.symm, hbad.2.symm⟩
  · have h1 : g ⟨y.val, by omega⟩ ⟨x.val, by omega⟩ = true := by
      simp [g, x.isLt, y.isLt, hxy.symm]
    have h2 := hcol ⟨y.val, by omega⟩ ⟨x.val, by omega⟩ hgt h1
    simp only [red, x.isLt, y.isLt, ↓reduceDIte] at h2
    rw [hc y x] at h2
    exact h2 ⟨hbad.2.symm, hbad.1.symm⟩
private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hk : k ≤ S.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro K hK
    by_contra! h
    apply hfree K hK
    intro x hx
    exact not_not.mp (by simpa only [mem_compl] using h x hx)
  have hle : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hle
  exact hle.trans (Nat.sub_le_sub_left hk n)
private lemma free_of_subset {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S :=
  fun K hK hKS => hT K hK (hKS.trans hST)
private lemma free_of_indep {V : Type*} {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
  intro K hK hKI
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hK.2
  exact hI (hKI ha) (hKI hb) hab (hK.1.1 ha hb hab)
private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))
private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]
private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb
private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ Q : SimpleGraph (Fin n), Q.CliqueFree 3 → ∃ s, Q.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := (Set.finite_Iic n).subset fun k hk => by
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact hne.csSup_mem hfin F hF
private lemma bound_of_good_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool)
    (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ z, G.Adj z x ∧ G.Adj z y)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
      (fun ht => Or.inl (by rwa [Sym2.eq_swap]))
      (fun hl => Or.inr (fun ⟨z, hzy, hzx⟩ => hl ⟨z, hzx, hzy⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => (ht.1 hx hy hxy).1, ht.2⟩
    obtain ⟨a, ha, b, hb, hab, hfalse⟩ := (hc t htG).2
    have hFab := ht.1 ha hb hab
    have htri : ∃ z, G.Adj z a ∧ G.Adj z b := by
      have hne : ¬ t ⊆ {a, b} := by
        intro hsub
        have := card_le_card hsub
        rw [ht.2, card_pair hab] at this
        omega
      obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
      have hza : z ≠ a := fun h => hz2 (by simp [h])
      have hzb : z ≠ b := fun h => hz2 (by simp [h])
      exact ⟨z, (ht.1 hz ha hza).1, (ht.1 hz hb hzb).1⟩
    have htrue : c s(a, b) = true := hFab.2.resolve_right (fun h => h htri)
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  obtain ⟨I, hI⟩ := H_attained F hF
  apply transversal_le_of_free G I hI.card_eq.ge
  intro K hK hKI
  by_cases h3 : 3 ≤ K.card
  · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
    obtain ⟨a, ha, b, hb, hab, htrue⟩ := (hc t htG).1
    exact hI.isIndepSet (hKI (htK ha)) (hKI (htK hb)) hab ⟨htG.1 ha hb hab, Or.inl htrue⟩
  · have h2 : K.card = 2 := by have := hK.2; omega
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
    have hlone : ¬ ∃ z, G.Adj z a ∧ G.Adj z b := by
      rintro ⟨z, hza, hzb⟩
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset (Fin n))) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset (Fin n)) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset (Fin n))) (mem_insert_self z ({a, b} : Finset (Fin n)))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb
    exact hI.isIndepSet (hKI (by simp)) (hKI (by simp)) hab ⟨hadj, Or.inr hlone⟩
private lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)
private lemma hypergraph_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := has_both_signs (row t) z (congrFun hz t) h0
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
private lemma core_with_two_triangles {n : ℕ} (hlink : H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (¬ OMA.TriangleEdgeColorable C) ∧
      (∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) := by
  classical
  let Good (D : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), D.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  let Arr (D : SimpleGraph (Fin n)) : Prop := ¬ ∃ c, Good D c
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arr G harrow
  have hC4 : C.CliqueFree 4 := hG.anti hCG
  have hbelow : ∀ D < C, ∃ c, Good D c := by
    intro D hlt
    by_contra hnc
    exact hlt.not_ge (hmin.2 hnc hlt.le)
  have hedge : ∃ u v, C.Adj u v := by
    by_contra! hno
    apply hmin.1
    refine ⟨fun _ => false, fun t ht => ?_⟩
    obtain ⟨a, b, _, hab, _⟩ := is3Clique_iff.mp ht
    exact (hno a b hab).elim
  have hdelE : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c := by
    intro e he
    apply hbelow (C.deleteEdges {e})
    refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
    intro heq
    have hnot : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
    rw [heq] at hnot
    exact hnot he
  have htri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
    intro a b hab
    obtain ⟨c, hc⟩ := hdelE s(a, b) hab
    by_contra! hno
    apply hmin.1
    refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
    intro heq
    change s(x, y) = s(a, b) at heq
    have hne : ¬ t ⊆ {a, b} := by
      intro hsub
      have := card_le_card hsub
      rw [ht.2, card_pair hab.ne] at this
      omega
    obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
    have hza : z ≠ a := fun h => hz2 (by simp [h])
    have hzb : z ≠ b := fun h => hz2 (by simp [h])
    have hmem : a ∈ t ∧ b ∈ t := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    exact hno z (ht.1 hz hmem.1 hza) (ht.1 hz hmem.2 hzb)
  have hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    let E := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
    let T := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
    let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
    let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeFinset)
    have hmem_pairs : ∀ {t : Finset (Fin n)} {a b : Fin n},
        s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
      intro t a b; simp [pairs, and_assoc]
    have hpairs_edge : ∀ (t : T) {e : Sym2 (Fin n)}, e ∈ pairs t.val → e ∈ C.edgeFinset := by
      intro t e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
        have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
        exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
    have hram : ¬ ∃ c : E → Bool, ∀ t : T,
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      rintro ⟨c, hc⟩
      apply hmin.1
      refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
      let t' : T := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
      obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
      have hep : e ∈ pairs t := Finset.mem_subtype.mp her
      have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
      constructor
      · induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
          exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
      · induction f using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
          exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
    have hmine : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      intro e
      obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
      refine ⟨fun x => c x.val, fun t hnot => ?_⟩
      have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
      have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
        refine ⟨?_, ht3.2⟩
        intro a ha b hb hab
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
        intro heq
        change s(a, b) = e.val at heq
        apply hnot
        refine Finset.mem_subtype.mpr ?_
        rw [← heq]
        exact hmem_pairs.mpr ⟨ha, hb, hab⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
      have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
      have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
      exact ⟨⟨⟨s(a, b), hpairs_edge t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
             ⟨⟨s(a', b'), hpairs_edge t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
    have hcard := hypergraph_density row hram hmine
    have hEcard : Fintype.card E = C.edgeFinset.card := Fintype.card_coe C.edgeFinset
    have hTcard : Fintype.card T = (C.cliqueFinset 3).card := Fintype.card_coe (C.cliqueFinset 3)
    omega
  have hdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := by
    intro v hv
    by_contra! hlt
    obtain ⟨u0, hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨c, hc⟩ := hbelow (C.deleteIncidenceSet v) (by
      refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
      intro heq
      have hbad : (C.deleteIncidenceSet v).Adj v u0 := by rwa [heq]
      exact (SimpleGraph.deleteIncidenceSet_adj.mp hbad).2.1 rfl)
    let N := C.neighborFinset v
    let k := N.card
    have hk : k ≤ 7 := by
      have : k = C.degree v := C.card_neighborFinset_eq_degree v
      omega
    let eqv : Fin k ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let L : SimpleGraph (Fin k) := {
      Adj := fun i j => C.Adj (eqv i).val (eqv j).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => C.irrefl h⟩ }
    have hL3 : L.CliqueFree 3 := by
      intro t ht
      obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := is3Clique_iff.mp ht
      exact not_four_clique hC4
        ((C.mem_neighborFinset v _).mp (eqv i).property)
        ((C.mem_neighborFinset v _).mp (eqv j).property)
        ((C.mem_neighborFinset v _).mp (eqv l).property)
        hij hil hjl
    let colEdge (i j : Fin k) : Bool := c s((eqv i).val, (eqv j).val)
    have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by simp [colEdge, Sym2.eq_swap]
    obtain ⟨d, hd⟩ := hlink k L hk hL3 colEdge hsym
    let colOf (x : Fin n) : Bool := if hx : x ∈ N then d (eqv.symm ⟨x, hx⟩) else false
    let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
      if x = v then colOf y else if y = v then colOf x else c s(x, y), by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]⟩
    apply hmin.1
    refine ⟨c', fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      subst htab
      have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
      have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
      have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
      have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
      have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
      let i := eqv.symm ⟨a, haN⟩
      let j := eqv.symm ⟨b, hbN⟩
      have heqvi : (eqv i).val = a := by simp [i]
      have heqvj : (eqv j).val = b := by simp [j]
      have hLij : L.Adj i j := by change C.Adj (eqv i).val (eqv j).val; rw [heqvi, heqvj]; exact hab'
      have hnot := hd i j hLij
      have hcva : c' s(v, a) = d i := by simp [c', colOf, haN, i]
      have hcvb : c' s(v, b) = d j := by simp [c', colOf, hbN, j]
      have hcab : c' s(a, b) = colEdge i j := by
        simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
      cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun h => hvt (h ▸ ha)
      have hbv : b ≠ v := fun h => hvt (h ▸ hb)
      have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
      have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
      exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
             ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
  exact ⟨C, hCG, hedge, htri, FullNeighborhood.double_common C hmin.1 hdelE, hdens, hdeg, hmin.1, hdelE⟩
private lemma link_eq_twice_tri {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    classical
    intro v
    let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
    have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [← hP]
    let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
    have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
      intro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
      refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
      exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
        (P.filter (fun p => f p = t)).card = 2 := by
      intro t ht
      obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp ht3
      have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : a ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : b ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
      have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by
            have hx1 : x ∈ t := by rw [← hfeq]; simp
            have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
            rwa [heq] at hx2
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by
            have hy1 : y ∈ t := by rw [← hfeq]; simp
            have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
            rwa [heq] at hy2
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (C.irrefl hxy).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (C.irrefl hxy).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
          · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
            rw [ht_eq]; ext z; simp [or_comm]
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcnt, Finset.sum_congr rfl hfib]
    simp [mul_comm]
private lemma sum_link_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have hstep := link_eq_twice_tri C
  simp_rw [hstep, ← Finset.mul_sum]
  have hsum3 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) =
      3 * (C.cliqueFinset 3).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h3 : ∀ t ∈ C.cliqueFinset 3, (∑ v : Fin n, if v ∈ t then 1 else 0) = 3 := by
      intro t ht
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (C.mem_cliqueFinset_iff.mp ht).2
    rw [Finset.sum_congr rfl h3]
    simp [mul_comm]
  rw [hsum3]
  omega
private lemma indep_two_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 4 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  by_contra! hno
  obtain ⟨S, hSA, hS4⟩ := exists_subset_card_eq hA
  apply hG S
  refine ⟨?_, hS4⟩
  intro x hx y hy hxy
  by_contra hna
  apply hno {x, y}
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact hSA ‹_›
  · intro u hu v hv huv hadj
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact huv rfl
  · exact card_pair hxy
private lemma indep_two_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 3 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  obtain ⟨S, hSA, hS3⟩ := exists_subset_card_eq hA
  obtain ⟨a, S', haS', heqS, hS'2⟩ := Finset.card_eq_succ.mp hS3
  obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
  have haS : a ∈ A := hSA (by rw [← heqS]; simp)
  have hbS : b ∈ A := hSA (by rw [← heqS]; simp)
  have hcS : c ∈ A := hSA (by rw [← heqS]; simp)
  have hab_ne : a ≠ b := fun h => haS' (by simp [h])
  have hac_ne : a ≠ c := fun h => haS' (by simp [h])
  by_cases hab : G.Adj a b
  · by_cases hac : G.Adj a c
    · by_cases hbc' : G.Adj b c
      · exact (h3 a haS b hbS c hcS ⟨hab, hac, hbc'⟩).elim
      · refine ⟨{b, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hbc⟩
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv rfl
          · exact hbc' hadj
          · exact hbc' hadj.symm
          · exact huv rfl
    · refine ⟨{a, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hac_ne⟩
      · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hac hadj
        · exact hac hadj.symm
        · exact huv rfl
  · refine ⟨{a, b}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hab_ne⟩
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hab hadj
      · exact hab hadj.symm
      · exact huv rfl
private lemma indep_three_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 6 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hxv, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hxv, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hI3⟩ := exists_subset_card_eq hN
    refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI3⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · have hM : 3 ≤ M.card := by omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => h3 a (erase_subset v A (filter_subset _ _ ha))
        b (erase_subset v A (filter_subset _ _ hb)) c (erase_subset v A (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K3_free_on G M hM3 hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj
private lemma indep_four_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  have hS3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
    fun a ha b hb c hc => h3 a (hSA ha) b (hSA hb) c (hSA hc)
  by_cases h4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h4
    obtain ⟨I, hIN, hI4⟩ := exists_subset_card_eq hdv
    refine ⟨I, hIN.trans ((filter_subset _ _).trans hSA), ?_, hI4⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact hS3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · push Not at h4
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 := by
      by_contra! hge3
      have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := fun v hv => by
        have := h4 v hv; have := hge3 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 27 := by
        rw [sum_congr rfl hall3]; simp [hS9]
      let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
      have hEcard : E.card = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
        rw [card_filter, sum_product]
        exact sum_congr rfl fun v _ => by rw [card_filter]
      have heven : Even E.card := by
        let H := G.induce (S : Set V)
        have hEq : E.card = ∑ v : S, H.degree v := by
          rw [hEcard]
          rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
          apply sum_congr rfl
          intro v _
          rw [← H.card_neighborFinset_eq_degree v]
          refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact congrArg Subtype.val h
          · intro y hy
            exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
        have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges H
        rw [hEq, hdegSum]
        exact ⟨H.edgeFinset.card, by ring⟩
      rw [hEcard, hsum] at heven
      obtain ⟨r, hr⟩ := heven
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 6 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => hS3 a (erase_subset v S (filter_subset _ _ ha))
        b (erase_subset v S (filter_subset _ _ hb)) c (erase_subset v S (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K3_free_on G M hM3 hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj
private lemma indep_three_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  by_cases h6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h6
    let N := S.filter (G.Adj v)
    have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI3⟩ := indep_three_of_K3_free_on G N hN3 hdv
    exact ⟨I, hIN.trans ((filter_subset _ _).trans hSA), hIi, hI3⟩
  · push Not at h6
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
      by_contra! hge5
      have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := fun v hv => by
        have := h6 v hv; have := hge5 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 45 := by
        rw [sum_congr rfl hall5]; simp [hS9]
      let H := G.induce (S : Set V)
      have hEq : (∑ v ∈ S, (S.filter (G.Adj v)).card) = ∑ v : S, H.degree v := by
        rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
        apply sum_congr rfl
        intro v _
        rw [← H.card_neighborFinset_eq_degree v]
        refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
      have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges H
      rw [hEq, hdegSum] at hsum
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 4 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K4_free G hG M hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj
private lemma indep_four_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 18 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hne, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 9 ≤ N.card
  · have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI4⟩ := indep_four_of_K3_free_on G N hN3 hN
    exact ⟨I, hIN.trans (filter_subset _ _), hIi, hI4⟩
  · have hM : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K4_free G hG M hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj
private lemma free_three_of_six {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
  classical
  by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
    have h3card : ({a, b, c} : Finset V).card = 3 := by
      have ha' : a ∉ ({b, c} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
      rw [card_insert_of_notMem ha', card_pair hbc.ne]
    have hrem : 0 < (W \ {a, b, c}).card := by
      have hsub : {a, b, c} ⊆ W := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub, h3card]; omega
    obtain ⟨d, hd⟩ := card_pos.mp hrem
    obtain ⟨hdW, hd3⟩ := mem_sdiff.mp hd
    simp only [mem_insert, mem_singleton, not_or] at hd3
    obtain ⟨hda, hdb, hdc⟩ := hd3
    have hnotall : ¬ (G.Adj d a ∧ G.Adj d b ∧ G.Adj d c) := fun ⟨h1, h2, h3⟩ =>
      not_four_clique hG h1 h2 h3 hab hac hbc
    have hnotri3 : ∀ p q r : V, ¬ G.Adj p r →
        ∀ u ∈ ({p, q, r} : Finset V), ∀ v ∈ ({p, q, r} : Finset V), ∀ w ∈ ({p, q, r} : Finset V),
          ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) := by
      intro p q r hnpr u hu v hv w hw ⟨huv, huw, hvw⟩
      simp only [mem_insert, mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | exact G.irrefl huv | exact G.irrefl huw | exact G.irrefl hvw | exact hnpr huv | exact hnpr huv.symm | exact hnpr huw | exact hnpr huw.symm | exact hnpr hvw | exact hnpr hvw.symm
    have hmake : ∀ x y z : V, x ∈ W → y ∈ W → z ∈ W →
        G.Adj x y → G.Adj x z → G.Adj y z →
        d ≠ x → d ≠ y → d ≠ z → ¬ G.Adj d x →
        ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
      intro x y z hx hy hz hxy hxz hyz hdx hdy hdz hndx
      by_cases hdy_adj : G.Adj d y
      · by_cases hdz_adj : G.Adj d z
        · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact ⟨z, hdz_adj.symm, hyz.symm⟩
            · exact (hndx huv).elim
            · exact ⟨z, hyz.symm, hdz_adj.symm⟩
            · exact (G.irrefl huv).elim
            · exact ⟨z, hyz.symm, hxz.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨z, hxz.symm, hyz.symm⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({y, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
        · refine ⟨{d, z, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d z x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact (hdz_adj huv).elim
            · exact (hndx huv).elim
            · exact (hdz_adj huv.symm).elim
            · exact (G.irrefl huv).elim
            · exact ⟨y, hyz, hxy.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨y, hxy.symm, hyz⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({z, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdz, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxz.ne.symm]
      · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · intro u hu v hv huv
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (G.irrefl huv).elim
          · exact (hdy_adj huv).elim
          · exact (hndx huv).elim
          · exact (hdy_adj huv.symm).elim
          · exact (G.irrefl huv).elim
          · exact ⟨z, hyz.symm, hxz.symm⟩
          · exact (hndx huv.symm).elim
          · exact ⟨z, hxz.symm, hyz.symm⟩
          · exact (G.irrefl huv).elim
        · have hd' : d ∉ ({y, x} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
          rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
    by_cases h1 : G.Adj d a
    · by_cases h2 : G.Adj d b
      · exact hmake c a b hc ha hb hac.symm hbc.symm hab hdc hda hdb (fun h3 => hnotall ⟨h1, h2, h3⟩)
      · exact hmake b a c hb ha hc hab.symm hbc hac hdb hda hdc h2
    · exact hmake a b c ha hb hc hab hac hbc hda hdb hdc h1
  · push Not at htri
    obtain ⟨I, hIW, hIi, hI3⟩ := indep_three_of_K3_free_on G W (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
    exact ⟨I, hIW, free_of_indep hIi, hI3⟩
private lemma free_four_of_nine {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 9 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
  classical
  by_cases hdeg4 : ∃ v ∈ W, 4 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, _, hdv⟩ := hdeg4
    obtain ⟨T, hTN, hT4⟩ := exists_subset_card_eq hdv
    exact ⟨T, hTN.trans (filter_subset _ _),
      free_of_neighbor_subset (fun u hu => (mem_filter.mp (hTN hu)).2), hT4⟩
  · push Not at hdeg4
    by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
      let Na := W.filter (G.Adj a)
      let D := Na.erase c
      have hcNa : c ∈ Na := mem_filter.mpr ⟨hc, hac⟩
      have hNa_le : Na.card ≤ 3 := by dsimp only [Na]; have := hdeg4 a ha; omega
      have hD_le : D.card ≤ 2 := by dsimp only [D]; rw [card_erase_of_mem hcNa]; omega
      let W' := W \ insert a D
      have hW'card : 6 ≤ W'.card := by
        dsimp only [W']
        have h1 : (insert a D).card ≤ 3 := (card_insert_le a D).trans (by omega)
        have h2 := card_sdiff_add_card_inter W (insert a D)
        have h3 : (W ∩ insert a D).card ≤ (insert a D).card := card_le_card inter_subset_right
        omega
      obtain ⟨T', hT'W', hT'free, hT'3⟩ := free_three_of_six G hG W' hW'card
      have haT' : a ∉ T' := fun h => (mem_sdiff.mp (hT'W' h)).2 (mem_insert_self a D)
      have hT'props := (free_iff_no_tri_no_lone hG T').mp hT'free
      have hT'_adj_a : ∀ x ∈ T', G.Adj a x → x = c := by
        intro x hx hax
        have hxW' := mem_sdiff.mp (hT'W' hx)
        have hxNa : x ∈ Na := mem_filter.mpr ⟨hxW'.1, hax⟩
        by_contra hne
        exact hxW'.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne, hxNa⟩))
      refine ⟨insert a T', insert_subset_iff.mpr ⟨ha, hT'W'.trans sdiff_subset⟩,
        (free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, by rw [card_insert_of_notMem haT', hT'3]⟩
      · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
        rcases mem_insert.mp hx with hxa | hx <;>
        rcases mem_insert.mp hy with hya | hy <;>
        rcases mem_insert.mp hz with hza | hz
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hza] at hxz; exact G.irrefl hxz
        · rw [hxa] at hxy hxz
          have h1 := hT'_adj_a y hy hxy
          have h2 := hT'_adj_a z hz hxz
          rw [h1, h2] at hyz; exact G.irrefl hyz
        · rw [hya, hza] at hyz; exact G.irrefl hyz
        · rw [hya] at hxy hyz
          have h1 := hT'_adj_a x hx hxy.symm
          have h2 := hT'_adj_a z hz hyz
          rw [h1, h2] at hxz; exact G.irrefl hxz
        · rw [hza] at hxz hyz
          have h1 := hT'_adj_a x hx hxz.symm
          have h2 := hT'_adj_a y hy hyz.symm
          rw [h1, h2] at hxy; exact G.irrefl hxy
        · exact hT'props.1 x hx y hy z hz ⟨hxy, hxz, hyz⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hxa | hx <;> rcases mem_insert.mp hy with hya | hy
        · rw [hxa, hya] at hxy; exact (G.irrefl hxy).elim
        · rw [hxa] at hxy ⊢
          have hyc := hT'_adj_a y hy hxy; rw [hyc]; exact ⟨b, hab.symm, hbc⟩
        · rw [hya] at hxy ⊢
          have hxc := hT'_adj_a x hx hxy.symm; rw [hxc]; exact ⟨b, hbc, hab.symm⟩
        · exact hT'props.2 x hx y hy hxy
    · push Not at htri
      obtain ⟨I, hIW, hIi, hI4⟩ := indep_four_of_K3_free_on G W
        (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
      exact ⟨I, hIW, free_of_indep hIi, hI4⟩
private lemma compatible_union_free {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S T : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
    (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
  classical
  have hSprops := (free_iff_no_tri_no_lone hG S).mp (free_of_neighbor_subset hSv)
  have hTprops := (free_iff_no_tri_no_lone hG T).mp hTfree
  refine (free_iff_no_tri_no_lone hG (S ∪ T)).mpr ⟨?_, ?_⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;>
    rcases mem_union.mp hb with hb | hb <;>
    rcases mem_union.mp hc with hc | hc
    · exact hSprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact (hsafe c hc).1 ⟨ha, hac.symm⟩ ⟨hb, hbc.symm⟩ hab.ne hab
    · exact (hsafe b hb).1 ⟨ha, hab.symm⟩ ⟨hc, hbc⟩ hac.ne hac
    · exact hcompat b hb c hc hbc a ha hab.symm hac.symm
    · exact (hsafe a ha).1 ⟨hb, hab⟩ ⟨hc, hac⟩ hbc.ne hbc
    · exact hcompat a ha c hc hac b hb hab hbc.symm
    · exact hcompat a ha b hb hab c hc hac hbc
    · exact hTprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hSprops.2 a ha b hb hab
    · obtain ⟨z, hz1, hz2⟩ := (hsafe b hb).2 a ha hab.symm
      exact ⟨z, hz2, hz1⟩
    · exact (hsafe a ha).2 b hb hab
    · exact hTprops.2 a ha b hb hab
private lemma partition_compatible_U34 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 9) :
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 9 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  constructor
  · intro hgt
    by_cases hA9 : 9 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI3⟩ := indep_three_of_K4_free G hG A hA9
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
    · have hW6 : 6 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT3⟩ := free_three_of_six G hG W hW6
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
  · intro hgt
    by_cases hA18 : 18 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI4⟩ := indep_four_of_K4_free G hG A hA18
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
    · have hW9 : 9 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT4⟩ := free_four_of_nine G hG W hW9
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]
private lemma extend_two_of_gt_four {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
  classical
  by_cases hA4 : 4 ≤ A.card
  · obtain ⟨I, hIA, hIi, hI2⟩ := indep_two_of_K4_free G hG A hA4
    refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
      (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hIA), hI2]
  · have hA3 : A.card = 3 := by omega
    have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
    obtain ⟨a, S', haS', heqA, hS'2⟩ := Finset.card_eq_succ.mp hA3
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
    have hAeq : A = {a, b, c} := heqA.symm
    have hab_ne : a ≠ b := fun h => haS' (by simp [h])
    have hac_ne : a ≠ c := fun h => haS' (by simp [h])
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        ·
          have hno2 : ∀ u ∈ S, ¬ (G.Adj a u ∧ G.Adj b u) := by
            intro u hu ⟨hau, hbu⟩
            have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
              have hsub : ({a, b} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨haA, hau.symm⟩
                · exact mem_filter.mpr ⟨hbA, hbu.symm⟩
              have := card_le_card hsub; rwa [card_pair hab_ne] at this
            have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
            omega
          have hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ ({a, b} : Finset (Fin n)) := by
            refine (free_iff_no_tri_no_lone hG {a, b}).mpr ⟨?_, ?_⟩
            · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
              simp only [mem_insert, mem_singleton] at hx hy hz
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
              all_goals first | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
            · intro x hx y hy hxy
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (G.irrefl hxy).elim
              · exact ⟨c, h2.symm, h3.symm⟩
              · exact ⟨c, h3.symm, h2.symm⟩
              · exact (G.irrefl hxy).elim
          have hTsub : ({a, b} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv hTfree
            (fun x hx => hsafe x (hTsub hx)) ?_, ?_⟩
          · intro x hx y hy hxy u hu hxu hyu
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact G.irrefl hxy
            · exact hno2 u hu ⟨hxu, hyu⟩
            · exact hno2 u hu ⟨hyu, hxu⟩
            · exact G.irrefl hxy
          · rw [card_union_of_disjoint (hdis.mono_right hTsub), card_pair hab_ne]
        · have hIi : G.IsIndepSet (({b, c} : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy hadj
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact h3 hadj
            · exact h3 hadj.symm
            · exact hxy rfl
          have hIsub : ({b, c} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {b, c}, compatible_union_free G hG v S {b, c} hSv (free_of_indep hIi)
            (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
          rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hbc]
      · have hIi : G.IsIndepSet (({a, c} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy hadj
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · exact h2 hadj
          · exact h2 hadj.symm
          · exact hxy rfl
        have hIsub : ({a, c} : Finset (Fin n)) ⊆ A := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        refine ⟨S ∪ {a, c}, compatible_union_free G hG v S {a, c} hSv (free_of_indep hIi)
          (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hac_ne]
    · have hIi : G.IsIndepSet (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact h1 hadj
        · exact h1 hadj.symm
        · exact hxy rfl
      have hIsub : ({a, b} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hab_ne]
private lemma lone_nbhd_indep {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (B : Finset (Fin n))
    (hB : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) :
    G.IsIndepSet (B : Set (Fin n)) := by
  intro x hx y hy _ hxy
  exact (hB x hx).2 ⟨y, (hB y hy).1.symm, hxy.symm⟩
private lemma full_nbhd_disj_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) :
    (∀ w ∈ L, ∀ u ∈ S, ¬ G.Adj w u) ∧ (∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2) := by
  refine ⟨fun w hw u hu hwu => (hL w hw).2 ⟨u, (hS u hu).symm, hwu.symm⟩,
    fun w1 hw1 w2 hw2 h12 => (hL w1 hw1).2 ⟨w2, (hL w2 hw2).1.symm, h12.symm⟩⟩
private lemma safe_for_union_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n)) (x : Fin n)
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hxS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hxL : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    G.IsIndepSet {a | a ∈ S ∪ L ∧ G.Adj x a} ∧
      ∀ a ∈ S ∪ L, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
  have hno := full_nbhd_disj_lone G v S L hS hL
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    rcases mem_union.mp ha.1 with haS | haL <;> rcases mem_union.mp hb.1 with hbS | hbL
    · exact hxS.1 ⟨haS, ha.2⟩ ⟨hbS, hb.2⟩ hab hadj
    · exact hno.1 b hbL a haS hadj.symm
    · exact hno.1 a haL b hbS hadj
    · exact hno.2 a haL b hbL hadj
  · intro a ha hxa
    rcases mem_union.mp ha with haS | haL
    · exact hxS.2 a haS hxa
    · exact hxL a haL hxa
private lemma Bstar_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (w : Fin n) (hwL : w ∈ L)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x)
    (hBsafeS : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hBsafeL : ∀ x ∈ B, ∀ w' ∈ L.erase w, G.Adj x w' → ∃ z, G.Adj z x ∧ G.Adj z w') :
    B.card ≤ 1 := by
  classical
  let S' := S ∪ L.erase w
  have hS'v : ∀ u ∈ S', G.Adj v u := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact hS u h1
    · exact (hL u (erase_subset w L h2)).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_right (erase_subset w L)), card_erase_of_mem hwL]
    have hwpos : 0 < L.card := card_pos.mpr ⟨w, hwL⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G w B hBlone
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi)
      (fun x hx => safe_for_union_lone G v S (L.erase w) x hS
        (fun w' hw' => hL w' (erase_subset w L hw')) (hBsafeS x hx) (hBsafeL x hx))
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_right (erase_subset w L))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega
private lemma Bstar_core_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (u : Fin n) (huS : u ∈ S)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x)
    (hBnoS : ∀ x ∈ B, ∀ a ∈ S.erase u, ¬ G.Adj x a)
    (hBsafeL : ∀ x ∈ B, ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    B.card ≤ 1 := by
  classical
  let S' := S.erase u ∪ L
  have hS'v : ∀ a ∈ S', G.Adj v a := by
    intro a ha
    rcases mem_union.mp ha with h1 | h2
    · exact hS a (erase_subset u S h1)
    · exact (hL a h2).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_left (erase_subset u S)), card_erase_of_mem huS]
    have hupos : 0 < S.card := card_pos.mpr ⟨u, huS⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G u B hBlone
  have hsafe : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S' ∧ G.Adj x a} ∧
      ∀ a ∈ S', G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
    intro x hx
    refine safe_for_union_lone G v (S.erase u) L x
      (fun a ha => hS a (erase_subset u S ha)) hL ?_ (hBsafeL x hx)
    refine ⟨?_, ?_⟩
    · intro a ha _ _ _ _
      exact (hBnoS x hx a ha.1 ha.2).elim
    · intro a ha hxa
      exact (hBnoS x hx a ha hxa).elim
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi) hsafe
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_left (erase_subset u S))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega
private lemma safe_indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S I : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S I)
    (hIi : G.IsIndepSet (I : Set (Fin n)))
    (hsafe : ∀ x ∈ I, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    S.card + I.card ≤ 11 := by
  have hUfree := compatible_union_free G hG v S I hSv (free_of_indep hIi) hsafe
    (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim)
  have hle := hno12 (S ∪ I) hUfree
  rwa [card_union_of_disjoint hdis] at hle
private lemma AT_has_lone_to_L {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (x : Fin n) (hxS : x ∉ S) (hxL : x ∉ L)
    (hsafeS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    ∃ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x := by
  by_contra! hnone
  have hxL' : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w := by
    intro w hw hxw
    obtain ⟨z, hzw, hzx⟩ := hnone w hw hxw.symm
    exact ⟨z, hzx, hzw⟩
  have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hUfree := compatible_union_free G hG v (S ∪ L) {x}
    (fun u hu => (mem_union.mp hu).elim (hS u) (fun h => (hL u h).1))
    (free_of_indep hIi)
    (fun y hy => by
      rw [mem_singleton.mp hy]
      exact safe_for_union_lone G v S L x hS hL hsafeS hxL')
    (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
  have hdis : Disjoint (S ∪ L) {x} :=
    disjoint_singleton_right.mpr (by simp [hxS, hxL])
  have hle := hno12 ((S ∪ L) ∪ {x}) hUfree
  rw [card_union_of_disjoint hdis, card_union_of_disjoint hdisSL, card_singleton] at hle
  omega
private lemma U_nine_two_le_ten {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 9) (hLcard : L.card = 2)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 5 := by
  classical
  obtain ⟨w1, w2, hw12, hLeq⟩ := card_eq_two.mp hLcard
  have hw1L : w1 ∈ L := by rw [hLeq]; simp
  have hw2L : w2 ∈ L := by rw [hLeq]; simp
  let AT := A \ L
  let B1 := AT.filter (fun x => (G.Adj w1 x ∧ ¬ ∃ z, G.Adj z w1 ∧ G.Adj z x) ∧
    ¬ (G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x))
  let N2 := AT.filter (fun x => G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x)
  have hATsub : AT ⊆ B1 ∪ N2 := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    by_cases h2 : G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
    · have hw1 : w = w1 := by
        rw [hLeq] at hwL; simp only [mem_insert, mem_singleton] at hwL
        rcases hwL with rfl | rfl
        · rfl
        · exact (h2 hwx).elim
      subst hw1
      exact mem_union_left _ (mem_filter.mpr ⟨hx, hwx, h2⟩)
  have hB1 : B1.card ≤ 1 := by
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w1 hw1L B1 ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp hyB).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2.1
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1
    · intro x hx w' hw' hxw'
      have hw'2 : w' = w2 := by
        have h1 := mem_erase.mp hw'
        rw [hLeq] at h1
        simp only [mem_insert, mem_singleton] at h1
        rcases h1.2 with rfl | rfl
        · exact (h1.1 rfl).elim
        · rfl
      subst hw'2
      by_contra hno
      exact (mem_filter.mp hx).2.2 ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
  have hN2 : N2.card ≤ 2 := by
    have hle := safe_indep_card_le G hG hno12 v S N2 hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w2 N2 (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hATle : AT.card ≤ 3 := (card_le_card hATsub).trans ((card_union_le B1 N2).trans (by omega))
  have hsplit : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
  omega
private lemma U_eight_three_props {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 8) (hLcard : L.card = 3)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 9 ∧
    2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 16 ∧
    ((∃ x ∈ A \ L, ∀ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x) → A.card ≤ 8) := by
  classical
  let AT := A \ L
  let lone (a b : Fin n) : Prop := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  let degL (x : Fin n) : ℕ := (L.filter (fun w => lone w x)).card
  have hpos : ∀ x ∈ AT, 1 ≤ degL x := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hwx⟩⟩
  let B1 := AT.filter (fun x => degL x = 1)
  let Q := AT.filter (fun x => 2 ≤ degL x)
  have hATcard : AT.card = B1.card + Q.card := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdis]
    congr 1
    ext x
    simp only [B1, Q, mem_union, mem_filter]
    constructor
    · intro hx
      have := hpos x hx
      by_cases h1 : degL x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB1w : ∀ w ∈ L, (B1.filter (fun x => lone w x)).card ≤ 1 := by
    intro w hwL
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w hwL (B1.filter (fun x => lone w x)) ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right (((filter_subset _ _).trans (filter_subset _ _)).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hyB).1).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx w' hw' hxw'
      by_contra hno
      have hlw' : lone w' x := ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
      have hlw : lone w x := (mem_filter.mp hx).2
      have hdeg1 : degL x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      have hne : w' ≠ w := (mem_erase.mp hw').1
      have hw'L : w' ∈ L := erase_subset w L hw'
      exact hne (card_le_one_iff.mp hdeg1.le (mem_filter.mpr ⟨hw'L, hlw'⟩) (mem_filter.mpr ⟨hwL, hlw⟩))
  have hNw : ∀ w ∈ L, (AT.filter (fun x => lone w x)).card ≤ 3 := by
    intro w hwL
    have hle := safe_indep_card_le G hG hno12 v S (AT.filter (fun x => lone w x)) hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w _ (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hsumB1 : B1.card = ∑ w ∈ L, (B1.filter (fun x => lone w x)).card := by
    have h1 : B1.card = ∑ x ∈ B1, degL x := by
      trans ∑ _x ∈ B1, 1
      · simp
      · exact sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
    rw [h1]
    simp_rw [degL, card_filter]
    rw [sum_comm]
  have hB1le3 : B1.card ≤ 3 := by
    rw [hsumB1]
    calc ∑ w ∈ L, (B1.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 1 := sum_le_sum hB1w
      _ = 3 := by simp [hLcard]
  have hsumAT : (∑ x ∈ AT, degL x) ≤ 9 := by
    have hswap : (∑ x ∈ AT, degL x) = ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
      simp_rw [degL, card_filter]; rw [sum_comm]
    rw [hswap]
    calc ∑ w ∈ L, (AT.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 3 := sum_le_sum hNw
      _ = 9 := by simp [hLcard]
  have hsumSplit : (∑ x ∈ AT, degL x) = B1.card + ∑ x ∈ Q, degL x := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : B1 ∪ Q = AT := by
      ext x; simp only [B1, Q, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have := hpos x hx
        by_cases h1 : degL x = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, sum_union hdis]
    congr 1
    trans ∑ _x ∈ B1, 1
    · exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    · simp
  have hQbound : 2 * Q.card + ∑ x ∈ Q, (degL x - 2) = ∑ x ∈ Q, degL x := by
    have hpt : ∀ x ∈ Q, 2 + (degL x - 2) = degL x := fun x hx => by have := (mem_filter.mp hx).2; omega
    rw [← sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hmain : 2 * AT.card + ∑ x ∈ Q, (degL x - 2) ≤ 12 := by omega
  have hAcard_eq : A.card = AT.card + 3 := by
    have : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
    omega
  have hAle9 : A.card ≤ 9 := by omega
  refine ⟨hAle9, ?_, ?_⟩
  · by_cases hA9 : A.card = 9
    · by_contra! hlt
      have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
      have hcompat : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
        intro x hx y hy hxy u hu hxu hyu
        have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hx, hxu.symm⟩
            · exact mem_filter.mpr ⟨hy, hyu.symm⟩
          have := card_le_card hsub
          rwa [card_pair hxy.ne] at this
        have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
        omega
      obtain ⟨T, hTA, hTfree, hT4⟩ := free_four_of_nine G hG A (by omega)
      have hUfree := compatible_union_free G hG v S T hS hTfree
        (fun x hx => hsafe x (hTA hx)) (fun x hx y hy => hcompat x (hTA hx) y (hTA hy))
      have hle := hno12 (S ∪ T) hUfree
      rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT4] at hle
      omega
    · omega
  · rintro ⟨x, hxAT, hxall⟩
    have hx3 : degL x = 3 := by
      have heq : L.filter (fun w => lone w x) = L := filter_true_of_mem fun w hw => hxall w hw
      dsimp only [degL]; rw [heq, hLcard]
    have hxQ : x ∈ Q := mem_filter.mpr ⟨hxAT, by omega⟩
    have hge1 : 1 ≤ ∑ y ∈ Q, (degL y - 2) := by
      have := single_le_sum (f := fun y => degL y - 2) (fun _ _ => Nat.zero_le _) hxQ
      omega
    omega
private lemma core_averaged_outsider_with_slack {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
      ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
    (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
      (((C.neighborFinset v).filter (G.Adj x)).card +
        ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
    (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
      (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
  classical
  have hper : ∀ v : Fin n,
      2 * n + (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        (∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
          (((C.neighborFinset v).filter (G.Adj x)).card +
            ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
        (∑ u ∈ C.neighborFinset v,
          (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      2 * (A v).card + C.degree v + 2 +
        ∑ u ∈ C.neighborFinset v, (G.degree u + loneDeg u) := by
    intro v
    let S := C.neighborFinset v
    let X := (insert v S)ᶜ
    let B := X \ A v
    have hAX : A v ⊆ X := by rw [hA v]; exact filter_subset _ _
    have hBX : B ⊆ X := sdiff_subset
    have hunsafe : ∀ x ∈ B,
        2 ≤ (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := by
      intro x hx
      have hxX : x ∈ X := (mem_sdiff.mp hx).1
      have hbad : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
          ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) := by
        intro hok
        apply (mem_sdiff.mp hx).2
        rw [hA v]
        exact mem_filter.mpr ⟨hxX, hok⟩
      by_cases hl : ∃ a ∈ S, G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a
      · obtain ⟨a, ha, hadj, hlone⟩ := hl
        have h1 : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
        have h2 : 0 < (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj, hlone⟩⟩
        omega
      · by_contra! hlt
        apply hbad
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab _
          have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact hab (card_le_one_iff.mp hle1 (mem_filter.mpr ha) (mem_filter.mpr hb))
        · intro a ha hadj
          by_contra hnone
          exact hl ⟨a, ha, hadj, hnone⟩
    have hBbound : 2 * B.card +
        (∑ x ∈ B, ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) ≤
        (∑ u ∈ S, (B.filter (G.Adj u)).card) +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
      have hpt : ∀ x ∈ B, 2 + ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2) =
          (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := fun x hx => by
        have := hunsafe x hx; omega
      calc
        2 * B.card + (∑ x ∈ B, ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2))
          = ∑ x ∈ B, (2 + ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ = ∑ x ∈ B, ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_congr rfl hpt
        _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ B, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_add_distrib
        _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ X, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
        _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) +
            (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
            congr 1
            · simp_rw [card_filter]; rw [sum_comm]
              exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
            · simp_rw [card_filter]; rw [sum_comm]
              refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
              have hiff : (G.Adj x u ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z u) ↔
                  (G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun ⟨z, hz1, hz2⟩ => h2 ⟨z, hz2, hz1⟩⟩
              exact if_congr hiff rfl rfl
    have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, ((A v).filter (G.Adj u)).card) =
        ∑ u ∈ S, (X.filter (G.Adj u)).card := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      have hdis : Disjoint (B.filter (G.Adj u)) ((A v).filter (G.Adj u)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hAX]
    have hcap : ∀ u ∈ S,
        (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
        (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card ≤ loneDeg u := by
      intro u hu
      have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
      constructor
      · have hdis1 : Disjoint (X.filter (G.Adj u)) (S.filter (C.Adj u)) := by
          apply Finset.disjoint_left.mpr
          intro x hx1 hx2
          exact (mem_compl.mp (mem_filter.mp hx1).1) (mem_insert_of_mem (mem_filter.mp hx2).1)
        have hnv : v ∉ (X.filter (G.Adj u)) ∪ (S.filter (C.Adj u)) := by
          intro hv
          rcases mem_union.mp hv with h1 | h2
          · exact (mem_compl.mp (mem_filter.mp h1).1) (mem_insert_self _ _)
          · exact C.notMem_neighborFinset_self v (mem_filter.mp h2).1
        have hsub : insert v ((X.filter (G.Adj u)) ∪ (S.filter (C.Adj u))) ⊆ G.neighborFinset u := by
          intro x hx
          apply (G.mem_neighborFinset u x).mpr
          rcases mem_insert.mp hx with rfl | hx
          · exact huv
          · rcases mem_union.mp hx with h1 | h2
            · exact (mem_filter.mp h1).2
            · exact hCG (mem_filter.mp h2).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hnv, card_union_of_disjoint hdis1, G.card_neighborFinset_eq_degree] at hle
        omega
      · rw [hloneDeg u]
        exact card_le_card (filter_subset_filter _ (subset_univ X))
    have hsumcap : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
        (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) +
        (∑ u ∈ S, (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
        ∑ u ∈ S, (G.degree u + loneDeg u) := by
      have h1 : (∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 +
          (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card +
          (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card))) ≤
          ∑ u ∈ S, (G.degree u + loneDeg u) :=
        sum_le_sum fun u hu => by have := hcap u hu; omega
      simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h1
    have hXcard : X.card + (S.card + 1) = n := by
      have hvS : v ∉ S := C.notMem_neighborFinset_self v
      change (insert v S)ᶜ.card + (S.card + 1) = n
      rw [← card_insert_of_notMem hvS, card_compl_add_card, Fintype.card_fin]
    have hAB : B.card + (A v).card = X.card := card_sdiff_add_card_eq_card hAX
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    dsimp only [S, X, B] at hBbound hpart hsumcap hXcard hScard hAB
    omega
  have hsum_per := sum_le_sum (s := Vc) fun v _ => hper v
  simp only [sum_add_distrib] at hsum_per
  have hlink_Vc : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv
      omega
    have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
    simp [he]
  have hdeg_Vc : (∑ v ∈ Vc, C.degree v) = ∑ v : Fin n, C.degree v := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    rw [hVc] at hv
    simp only [mem_filter, mem_univ, true_and, not_lt] at hv
    omega
  have hlink_ge : 3 * ∑ v ∈ Vc, C.degree v ≤
      ∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    rw [hlink_Vc, sum_link_eq_six_tri, hdeg_Vc, C.sum_degrees_eq_twice_card_edges]
    omega
  have hswap : ∀ f : Fin n → ℕ,
      (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) = ∑ v ∈ Vc, C.degree v * f v := by
    intro f
    have hfull : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) =
        ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u := by
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      have h0 : C.degree v = 0 := by
        rw [hVc] at hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
      have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
      simp [he]
    rw [hfull]
    have h1 : (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u) = ∑ u : Fin n, C.degree u * f u := by
      have hN : ∀ v : Fin n, C.neighborFinset v = univ.filter (C.Adj v) := fun v => by ext; simp
      simp_rw [hN, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      have h2 : (∑ v : Fin n, if C.Adj v u then f u else 0) =
          ∑ _v ∈ C.neighborFinset u, f u := by
        rw [hN, sum_filter]
        exact sum_congr rfl fun v _ => by simp [C.adj_comm]
      rw [h2, sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree]
    rw [h1]
    symm
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
    simp [h0]
  rw [hswap (fun u => G.degree u), hswap loneDeg] at hsum_per
  simp only [mul_add, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum_per ⊢
  omega
theorem case_ge53 {n : ℕ} (hn : 53 ≤ n) (hHeq : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11) :
    G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  have hlink : H1 := certified_link7
  have hdeg11 : ∀ v : Fin n, G.degree v ≤ 11 := by
    intro v
    have hv := hdeg v
    rw [← SimpleGraph.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at hv
    exact hv
  by_cases hcol : ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  · obtain ⟨c, hc⟩ := hcol
    simpa [hHeq] using bound_of_good_coloring G c hc
  by_cases hfree12 : ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 12 ≤ U.card
  · obtain ⟨U, hUfree, hU12⟩ := hfree12
    exact transversal_le_of_free G U hU12 hUfree
  have hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11 := by
    intro U hUfree
    by_contra! hgt
    exact hfree12 ⟨U, hUfree, hgt⟩
  obtain ⟨C, hCG, ⟨u0, v0, huv0⟩, hCtri, hCtwo, hCdens, hCdeg, hCbad, hCdel⟩ := core_with_two_triangles hlink G hG hcol
  let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
  have hVcne : Vc.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj u0).mpr ⟨v0, huv0⟩⟩⟩
  let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c l : ℕ) : ℕ :=
    if c = 8 then (if l = 3 then 16 else 19)
    else if c = 9 then (if l = 2 then 10 else 11)
    else if c = 10 then 4 else 0
  have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle
  have hUbound : ∀ v ∈ Vc,
      2 * (A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        Uval (C.degree v) (loneDeg v) := by
    intro v hvVc
    have hvpos : 0 < C.degree v := (mem_filter.mp hvVc).2
    have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
    have hcv11 : C.degree v ≤ 11 := (C.degree_le_of_le (v := v) hCG).trans (hdeg11 v)
    let S := C.neighborFinset v
    let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
    have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
    have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
      (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
    have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
    have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hLA : L ⊆ A v := by
      intro w hw
      have hlw := (mem_filter.mp hw).2
      have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
        hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
      refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
        fun a ha hwa => (hnw a ha hwa).elim⟩
      intro hmem
      rcases mem_insert.mp hmem with rfl | hS
      · exact G.irrefl hlw.1
      · exact (disjoint_left.mp hdisSL hS) hw
    have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 9 := by
      intro u hu
      have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
      have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
      have hvw : v ≠ w := hwv.ne.symm
      have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
      have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
      have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
        intro x hx
        apply (G.mem_neighborFinset u x).mpr
        rcases mem_insert.mp hx with rfl | hx
        · exact hCG huvC.symm
        · rcases mem_insert.mp hx with rfl | hx
          · exact hCG hwu.symm
          · exact (mem_filter.mp hx).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
        G.card_neighborFinset_eq_degree] at hle
      have := hdeg11 u
      omega
    have hpc := partition_compatible_U34 G hG v S (A v) hSv hdis hsafe hpartCap
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · by_cases hl3 : loneDeg v = 3
      · simp only [Uval, h8, hl3, ↓reduceIte]
        exact (U_eight_three_props G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl3 hLA hdis hsafe).2.1
      · simp only [Uval, h8, hl3, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.2 hgt
        have := hno12 U hUfree; omega
    · by_cases hl2 : loneDeg v = 2
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        have hle5 := U_nine_two_le_ten G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl2 hLA hdis hsafe
        omega
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.1 hgt
        have := hno12 U hUfree; omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUfree, hUcard⟩ := extend_two_of_gt_four G hG v S (A v) hSv hdis hsafe hgt
      have := hno12 U hUfree; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A v).card)
      have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
        rw [← SimpleGraph.isClique_compl, coe_singleton]
        exact SimpleGraph.isClique_singleton x
      have hUfree := compatible_union_free G hG v S {x} hSv (free_of_indep hIi)
        (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
        (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
      have hle := hno12 (S ∪ {x}) hUfree
      rw [card_union_of_disjoint (hdis.mono_right (singleton_subset_iff.mpr hx)), card_singleton, hScard, h11] at hle
      omega
  have havg := core_averaged_outsider_with_slack G C hCG hCdens Vc rfl loneDeg (fun _ => rfl) A (fun _ => rfl)
  have hsumU : (∑ v ∈ Vc, 2 * (A v).card) ≤
      ∑ v ∈ Vc, ((∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + Uval (C.degree v) (loneDeg v)) :=
    sum_le_sum hUbound
  have hexv : ∃ v ∈ Vc, 2 * n + 2 * C.degree v ≤
      Uval (C.degree v) (loneDeg v) + 2 + C.degree v * (G.degree v + loneDeg v) := by
    by_contra! hgtall
    have hstrict := Finset.sum_lt_sum_of_nonempty hVcne hgtall
    simp only [sum_add_distrib] at havg hsumU hstrict
    omega
  obtain ⟨v, hv, hvin⟩ := hexv
  have hcv8 : 8 ≤ C.degree v := hCdeg v (mem_filter.mp hv).2
  have hgv11 : G.degree v ≤ 11 := hdeg11 v
  have hcl := hcl_le_g v
  have hvcond : G.degree v = 11 := by
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · simp only [Uval, h8, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte] at hvin; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte] at hvin; omega
  let B := univ.filter fun u : Fin n => 0 < C.degree u ∧ G.degree u = 11
  have hB : B.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2, hvcond⟩⟩
  have heq (a : Fin n) : (C.neighborFinset a).filter (· ∉ B) =
      (C.neighborFinset a).filter (fun u => G.degree u < 11) := by
    ext u
    simp only [mem_filter, B, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hnB⟩
      have hpos := (C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp hu).symm⟩
      exact ⟨hu, Nat.lt_of_le_of_ne (hdeg11 u) fun h => hnB ⟨hpos,h⟩⟩
    · rintro ⟨hu,hlt⟩
      exact ⟨hu, fun h => (Nat.ne_of_lt hlt) h.2⟩
  have hprof (a : Fin n) (ha : a ∈ B) := FullNeighborhood.weak_core_profile hn G C hG hCG hno12
    hdeg11 hCdeg hCtwo a (mem_filter.mp ha).2.2 (mem_filter.mp ha).2.1
  exfalso
  apply Clique151Rank.weighted_core_contradiction C B hCbad hCdel hB
  · exact fun a ha => (hprof a ha).1
  · intro a ha
    rw [heq]
    have ht := (hprof a ha).2.1
    rw [link_eq_twice_tri C a] at ht
    omega
  · exact hCtwo
theorem case_ge53_unbounded {n : ℕ} (hn : 53 ≤ n) (hH : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  by_cases hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11
  · exact case_ge53 hn hH G hG hdeg
  push_neg at hdeg
  obtain ⟨v,hv⟩ := hdeg
  exact transversal_le_of_free G (univ.filter (G.Adj v)) hv
    (free_of_neighbor_subset (fun u hu => (mem_filter.mp hu).2))
end FullNeighborhood.Case53Support
end
end
end
end
end
end
end
end Part12

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1.H1 := by
  intro n G hG hH9 hH12 _ _ _
  have hcases : Erdos151.H n = 9 ∨ Erdos151.H n = 10 ∨ Erdos151.H n = 11 ∨ Erdos151.H n = 12 := by omega
  rcases hcases with h9 | h10 | h11 | h12
  · by_cases small : n ≤ 25
    · have h8 := Part9to11.Erdos151Research.SmallThresholds.at_most_eight small
      omega
    · exact Part9to11.Erdos151Research.bound_at_most_nine (by omega) (by omega) G hG
  · exact Part9to11.Erdos151Research.ThresholdTen.cliqueFree_four_threshold_ten n h10 G hG
  · exact Part9to11.Erdos151Research.ThresholdEleven.cliqueFree_four_threshold_eleven n h11 G hG
  · have hn53 : 53 ≤ n := PartR53.r312_ge_53 n (by omega)
    rw [h12]
    exact Part12.FullNeighborhood.Case53Support.case_ge53_unbounded hn53 h12 G hG
