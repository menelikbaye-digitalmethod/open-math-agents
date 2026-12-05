import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4
-- Credit: @LRC07
/-!
# A rectangular hyperbola obstruction for the 37-point problem

A strictly increasing labelling of the triples of eight ordered indices,
in the componentwise order, admits a rainbow five-set. The case analysis
is a generated term using ordinary order transitivity and equality.
On xy = 1 the squared radius times four is
(1+XY)(1+YZ)(1+ZX)/(XYZ), where X,Y,Z are squared abscissas.
It is enough for the product of the first four squared abscissas to
exceed one. Among 13 distinct values, take the last eight, or take the
first eight in reverse order with the coordinates exchanged.
Consequently, no rectangular hyperbola contains 25 counterexample points.

We use the four-cycle setup of bnb9001 (#60657, #60680, #60693, #60703,
#130405, #130417, #130426, Apache-2.0). The three-set estimate below
is adapted from #130426. H1 and H2 isolate the counting and conic inputs.
Grouping by the full conic section rather than only the centre gives
at most two sections of size at least 17. Their sizes sum to at most 41.
A section of size m contributes at most (4m-66) choose(floor(m/2),2)
above the linear budget, hence at most 2036 in total (24 and 17).
This leaves EX ≥ 43252 + 19 Def' for the last hypothesis.
-/
namespace OrderedRainbow
private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : (∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 8 ∧ d < e ∧ e < g ∧ g < 8 ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g))
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 8) ∧ ([f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 8) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem eight (f : ℕ → ℕ → ℕ → ℝ) (mono : (∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 8 ∧ d < e ∧ e < g ∧ g < 8 ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g)) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 8) ∧ ([f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]).Nodup := by
  by_contra no
  have c01234 := collisions f mono no 0 1 2 3 4 (by decide)
  have c01235 := collisions f mono no 0 1 2 3 5 (by decide)
  have c01236 := collisions f mono no 0 1 2 3 6 (by decide)
  have c01237 := collisions f mono no 0 1 2 3 7 (by decide)
  have c01245 := collisions f mono no 0 1 2 4 5 (by decide)
  have c01247 := collisions f mono no 0 1 2 4 7 (by decide)
  have c01257 := collisions f mono no 0 1 2 5 7 (by decide)
  have c01267 := collisions f mono no 0 1 2 6 7 (by decide)
  have c01345 := collisions f mono no 0 1 3 4 5 (by decide)
  have c01346 := collisions f mono no 0 1 3 4 6 (by decide)
  have c01347 := collisions f mono no 0 1 3 4 7 (by decide)
  have c01356 := collisions f mono no 0 1 3 5 6 (by decide)
  have c01357 := collisions f mono no 0 1 3 5 7 (by decide)
  have c01367 := collisions f mono no 0 1 3 6 7 (by decide)
  have c01456 := collisions f mono no 0 1 4 5 6 (by decide)
  have c01457 := collisions f mono no 0 1 4 5 7 (by decide)
  have c01467 := collisions f mono no 0 1 4 6 7 (by decide)
  have c02345 := collisions f mono no 0 2 3 4 5 (by decide)
  have c02346 := collisions f mono no 0 2 3 4 6 (by decide)
  have c02347 := collisions f mono no 0 2 3 4 7 (by decide)
  have c02356 := collisions f mono no 0 2 3 5 6 (by decide)
  have c02357 := collisions f mono no 0 2 3 5 7 (by decide)
  have c02367 := collisions f mono no 0 2 3 6 7 (by decide)
  have c02456 := collisions f mono no 0 2 4 5 6 (by decide)
  have c02467 := collisions f mono no 0 2 4 6 7 (by decide)
  have c02567 := collisions f mono no 0 2 5 6 7 (by decide)
  have c03456 := collisions f mono no 0 3 4 5 6 (by decide)
  have c04567 := collisions f mono no 0 4 5 6 7 (by decide)
  have c12346 := collisions f mono no 1 2 3 4 6 (by decide)
  have c12347 := collisions f mono no 1 2 3 4 7 (by decide)
  have c12357 := collisions f mono no 1 2 3 5 7 (by decide)
  have c12367 := collisions f mono no 1 2 3 6 7 (by decide)
  have c12467 := collisions f mono no 1 2 4 6 7 (by decide)
  have h035_046 := mono 0 3 5 0 4 6 (by decide)
  have h035_246 := mono 0 3 5 2 4 6 (by decide)
  have h017_027 := mono 0 1 7 0 2 7 (by decide)
  have h035_045 := mono 0 3 5 0 4 5 (by decide)
  have h035_145 := mono 0 3 5 1 4 5 (by decide)
  have h145_246 := mono 1 4 5 2 4 6 (by decide)
  have h047_057 := mono 0 4 7 0 5 7 (by decide)
  have h035_146 := mono 0 3 5 1 4 6 (by decide)
  have h146_246 := mono 1 4 6 2 4 6 (by decide)
  have h146_147 := mono 1 4 6 1 4 7 (by decide)
  have h057_067 := mono 0 5 7 0 6 7 (by decide)
  have h035_056 := mono 0 3 5 0 5 6 (by decide)
  have h035_256 := mono 0 3 5 2 5 6 (by decide)
  have h246_256 := mono 2 4 6 2 5 6 (by decide)
  have h246_257 := mono 2 4 6 2 5 7 (by decide)
  have h035_036 := mono 0 3 5 0 3 6 (by decide)
  have h035_136 := mono 0 3 5 1 3 6 (by decide)
  have h035_236 := mono 0 3 5 2 3 6 (by decide)
  have h136_236 := mono 1 3 6 2 3 6 (by decide)
  have h236_247 := mono 2 3 6 2 4 7 (by decide)
  have h237_247 := mono 2 3 7 2 4 7 (by decide)
  have h136_247 := mono 1 3 6 2 4 7 (by decide)
  have h137_247 := mono 1 3 7 2 4 7 (by decide)
  have h034_235 := mono 0 3 4 2 3 5 (by decide)
  have h234_235 := mono 2 3 4 2 3 5 (by decide)
  have h027_037 := mono 0 2 7 0 3 7 (by decide)
  have h027_047 := mono 0 2 7 0 4 7 (by decide)
  have h135_235 := mono 1 3 5 2 3 5 (by decide)
  have h027_127 := mono 0 2 7 1 2 7 (by decide)
  have h027_137 := mono 0 2 7 1 3 7 (by decide)
  have h027_157 := mono 0 2 7 1 5 7 (by decide)
  have h047_157 := mono 0 4 7 1 5 7 (by decide)
  have h034_035 := mono 0 3 4 0 3 5 (by decide)
  have h034_135 := mono 0 3 4 1 3 5 (by decide)
  have h037_057 := mono 0 3 7 0 5 7 (by decide)
  have h034_134 := mono 0 3 4 1 3 4 (by decide)
  have h134_235 := mono 1 3 4 2 3 5 (by decide)
  have h037_047 := mono 0 3 7 0 4 7 (by decide)
  have h134_234 := mono 1 3 4 2 3 4 (by decide)
  have h027_147 := mono 0 2 7 1 4 7 (by decide)
  have h135_136 := mono 1 3 5 1 3 6 (by decide)
  have h135_236 := mono 1 3 5 2 3 6 (by decide)
  have h023_035 := mono 0 2 3 0 3 5 (by decide)
  have h024_035 := mono 0 2 4 0 3 5 (by decide)
  have h123_124 := mono 1 2 3 1 2 4 (by decide)
  have h124_234 := mono 1 2 4 2 3 4 (by decide)
  have h123_234 := mono 1 2 3 2 3 4 (by decide)
  have h123_235 := mono 1 2 3 2 3 5 (by decide)
  have h017_127 := mono 0 1 7 1 2 7 (by decide)
  have h023_036 := mono 0 2 3 0 3 6 (by decide)
  have h024_036 := mono 0 2 4 0 3 6 (by decide)
  have h023_024 := mono 0 2 3 0 2 4 (by decide)
  have h023_124 := mono 0 2 3 1 2 4 (by decide)
  have h124_136 := mono 1 2 4 1 3 6 (by decide)
  have h024_034 := mono 0 2 4 0 3 4 (by decide)
  have h123_134 := mono 1 2 3 1 3 4 (by decide)
  have h134_136 := mono 1 3 4 1 3 6 (by decide)
  have h123_136 := mono 1 2 3 1 3 6 (by decide)
  have h136_137 := mono 1 3 6 1 3 7 (by decide)
  have h236_237 := mono 2 3 6 2 3 7 (by decide)
  have h147_167 := mono 1 4 7 1 6 7 (by decide)
  have h024_135 := mono 0 2 4 1 3 5 (by decide)
  have h024_134 := mono 0 2 4 1 3 4 (by decide)
  have h025_035 := mono 0 2 5 0 3 5 (by decide)
  have h124_125 := mono 1 2 4 1 2 5 (by decide)
  have h125_126 := mono 1 2 5 1 2 6 (by decide)
  have h125_136 := mono 1 2 5 1 3 6 (by decide)
  have h125_146 := mono 1 2 5 1 4 6 (by decide)
  have h124_134 := mono 1 2 4 1 3 4 (by decide)
  have h026_027 := mono 0 2 6 0 2 7 (by decide)
  have h023_034 := mono 0 2 3 0 3 4 (by decide)
  have h015_016 := mono 0 1 5 0 1 6 (by decide)
  have h125_135 := mono 1 2 5 1 3 5 (by decide)
  have h034_045 := mono 0 3 4 0 4 5 (by decide)
  have h034_145 := mono 0 3 4 1 4 5 (by decide)
  have h046_056 := mono 0 4 6 0 5 6 (by decide)
  have h135_145 := mono 1 3 5 1 4 5 (by decide)
  have h135_146 := mono 1 3 5 1 4 6 (by decide)
  have h124_245 := mono 1 2 4 2 4 5 (by decide)
  have h235_245 := mono 2 3 5 2 4 5 (by decide)
  have h136_246 := mono 1 3 6 2 4 6 (by decide)
  have h015_017 := mono 0 1 5 0 1 7 (by decide)
  have h025_026 := mono 0 2 5 0 2 6 (by decide)
  have h016_017 := mono 0 1 6 0 1 7 (by decide)
  have h036_046 := mono 0 3 6 0 4 6 (by decide)
  have h124_135 := mono 1 2 4 1 3 5 (by decide)
  have h025_045 := mono 0 2 5 0 4 5 (by decide)
  have h123_145 := mono 1 2 3 1 4 5 (by decide)
  have h125_145 := mono 1 2 5 1 4 5 (by decide)
  have h234_245 := mono 2 3 4 2 4 5 (by decide)
  have h145_245 := mono 1 4 5 2 4 5 (by decide)
  have h123_135 := mono 1 2 3 1 3 5 (by decide)
  have h136_146 := mono 1 3 6 1 4 6 (by decide)
  have h045_046 := mono 0 4 5 0 4 6 (by decide)
  have h046_146 := mono 0 4 6 1 4 6 (by decide)
  have h124_126 := mono 1 2 4 1 2 6 (by decide)
  have h126_136 := mono 1 2 6 1 3 6 (by decide)
  have h037_067 := mono 0 3 7 0 6 7 (by decide)
  have h047_067 := mono 0 4 7 0 6 7 (by decide)
  have h125_235 := mono 1 2 5 2 3 5 (by decide)
  have h034_036 := mono 0 3 4 0 3 6 (by decide)
  have h124_145 := mono 1 2 4 1 4 5 (by decide)
  have h016_047 := mono 0 1 6 0 4 7 (by decide)
  have h046_047 := mono 0 4 6 0 4 7 (by decide)
  have h026_036 := mono 0 2 6 0 3 6 (by decide)
  have h036_037 := mono 0 3 6 0 3 7 (by decide)
  have h235_345 := mono 2 3 5 3 4 5 (by decide)
  have h145_345 := mono 1 4 5 3 4 5 (by decide)
  have h145_346 := mono 1 4 5 3 4 6 (by decide)
  have h034_046 := mono 0 3 4 0 4 6 (by decide)
  have h124_146 := mono 1 2 4 1 4 6 (by decide)
  have h145_146 := mono 1 4 5 1 4 6 (by decide)
  have h056_067 := mono 0 5 6 0 6 7 (by decide)
  have h134_135 := mono 1 3 4 1 3 5 (by decide)
  have h234_246 := mono 2 3 4 2 4 6 (by decide)
  have h234_256 := mono 2 3 4 2 5 6 (by decide)
  have h147_257 := mono 1 4 7 2 5 7 (by decide)
  have h147_247 := mono 1 4 7 2 4 7 (by decide)
  have h016_057 := mono 0 1 6 0 5 7 (by decide)
  have h046_057 := mono 0 4 6 0 5 7 (by decide)
  have h056_057 := mono 0 5 6 0 5 7 (by decide)
  have h137_147 := mono 1 3 7 1 4 7 (by decide)
  have h037_137 := mono 0 3 7 1 3 7 (by decide)
  have h037_157 := mono 0 3 7 1 5 7 (by decide)
  have h147_157 := mono 1 4 7 1 5 7 (by decide)
  have h036_136 := mono 0 3 6 1 3 6 (by decide)
  have h124_237 := mono 1 2 4 2 3 7 (by decide)
  have h127_237 := mono 1 2 7 2 3 7 (by decide)
  have h134_237 := mono 1 3 4 2 3 7 (by decide)
  have h137_237 := mono 1 3 7 2 3 7 (by decide)
  have h136_237 := mono 1 3 6 2 3 7 (by decide)
  have h235_236 := mono 2 3 5 2 3 6 (by decide)
  have h035_245 := mono 0 3 5 2 4 5 (by decide)
  have h235_246 := mono 2 3 5 2 4 6 (by decide)
  have h026_057 := mono 0 2 6 0 5 7 (by decide)
  have h036_057 := mono 0 3 6 0 5 7 (by decide)
  have h025_036 := mono 0 2 5 0 3 6 (by decide)
  have h125_237 := mono 1 2 5 2 3 7 (by decide)
  have h135_237 := mono 1 3 5 2 3 7 (by decide)
  have h017_037 := mono 0 1 7 0 3 7 (by decide)
  have h123_125 := mono 1 2 3 1 2 5 (by decide)
  have h017_047 := mono 0 1 7 0 4 7 (by decide)
  have h023_026 := mono 0 2 3 0 2 6 (by decide)
  have h024_026 := mono 0 2 4 0 2 6 (by decide)
  have h127_137 := mono 1 2 7 1 3 7 (by decide)
  have h014_017 := mono 0 1 4 0 1 7 (by decide)
  have h036_146 := mono 0 3 6 1 4 6 (by decide)
  have h036_246 := mono 0 3 6 2 4 6 (by decide)
  have h036_056 := mono 0 3 6 0 5 6 (by decide)
  have h036_256 := mono 0 3 6 2 5 6 (by decide)
  have h035_135 := mono 0 3 5 1 3 5 (by decide)
  have h135_137 := mono 1 3 5 1 3 7 (by decide)
  have h146_456 := mono 1 4 6 4 5 6 (by decide)
  have h256_456 := mono 2 5 6 4 5 6 (by decide)
  have h247_457 := mono 2 4 7 4 5 7 (by decide)
  have h247_257 := mono 2 4 7 2 5 7 (by decide)
  have h246_247 := mono 2 4 6 2 4 7 (by decide)
  have h067_167 := mono 0 6 7 1 6 7 (by decide)
  have h135_245 := mono 1 3 5 2 4 5 (by decide)
  have h146_247 := mono 1 4 6 2 4 7 (by decide)
  have h235_237 := mono 2 3 5 2 3 7 (by decide)
  have h057_157 := mono 0 5 7 1 5 7 (by decide)
  have h025_135 := mono 0 2 5 1 3 5 (by decide)
  exact (split5 c02357
    (fun e0 => (split5 c02467
      (fun e => (ne_of_lt (Eq.trans_lt e0 h035_046) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h035_246) e))
      (fun e1 => (split5 c01457
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_145) e))
        (fun e => (ne_of_lt (LT.lt.trans_eq h145_246 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_246 (Eq.symm e1)) h047_057) (Eq.symm e)))
        (fun e2 => (split5 c01467
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_046) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_146) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h146_246 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h146_147 (Eq.symm e2)) h057_067) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h057_067) (Eq.symm e)))))))
      (fun e1 => (split5 c02567
        (fun e => (ne_of_lt (Eq.trans_lt e0 h035_056) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h035_256) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h057_067 e1) h246_256) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h246_256) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h246_257) e))))
      (fun e1 => (split5 c01367
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_036) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e0) h035_136) e))
        (fun e2 => (split5 c02367
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_036) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_236) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h136_236) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h236_247 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h237_247 (Eq.symm e1)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h136_247 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h137_247 (Eq.symm e1)) (Eq.symm e)))))))
    (fun e0 => (split5 c02347
      (fun e => (ne_of_lt (LT.lt.trans_eq h034_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h027_037) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h027_047) (Eq.symm e)))
      (fun e1 => (split5 c12357
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h027_127) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h027_127) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h027_137) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h027_157) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h047_157) (Eq.symm e)))))))
    (fun e0 => (split5 c02347
      (fun e1 => (split5 c01357
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e1) h034_035) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e1) h034_135) e))
        (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h037_057) (Eq.symm e)))
        (fun e2 => (split5 c01347
          (fun e => (ne_of_lt (LT.lt.trans_eq h017_027 e1) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e1) h034_134) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h037_047) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h047_057 e2) e))))))
      (fun e1 => (split5 c12347
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e1)) h027_127) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h027_127) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h027_137) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h027_147) (Eq.symm e)))
        (fun e2 => (split5 c12357
          (fun e3 => (split5 c12367
            (fun e => (ne_of_lt (Eq.trans_lt e3 h135_136) e))
            (fun e => (ne_of_lt (Eq.trans_lt e3 h135_236) e))
            (fun e4 => (split5 c01357
              (fun e5 => (split5 c01237
                (fun e => (ne_of_lt (LT.lt.trans_eq h023_035 (Eq.symm e5)) (Eq.symm e)))
                (fun e6 => (split5 c01247
                  (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e5)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h123_124) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h135_235) (Eq.symm e0)) h037_047) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h123_234 (Eq.symm e1)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h123_235 (Eq.symm e0)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h135_235) (Eq.symm e0)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h017_127 e3) e))
              (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h037_057) (Eq.symm e)))
              (fun e5 => (split5 c01367
                (fun e6 => (split5 c01237
                  (fun e => (ne_of_lt (LT.lt.trans_eq h023_036 (Eq.symm e6)) (Eq.symm e)))
                  (fun e7 => (split5 c01247
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_036 (Eq.symm e6)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h123_124) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h135_235) (Eq.symm e0)) h037_047) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h123_234 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h123_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h135_235) (Eq.symm e0)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_127 e3) h135_136) e))
                (fun e6 => (split5 c01237
                  (fun e7 => (split5 c01247
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h023_024) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h023_124) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_136 (Eq.symm e6)) h037_047) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h135_136) (Eq.symm e6)) h037_047) (Eq.symm e)))))
                  (fun e7 => (split5 c01247
                    (fun e8 => (split5 c01347
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h123_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h134_136 (Eq.symm e6)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_136 (Eq.symm e6)) h037_047) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h047_057 e5) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h123_124) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_136 (Eq.symm e6)) h037_047) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h135_136) (Eq.symm e6)) h037_047) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h123_234 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h123_136 (Eq.symm e6)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h135_136) (Eq.symm e6)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h136_137 (Eq.symm e5)) h057_067) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h057_067) (Eq.symm e)))))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h236_237 (Eq.symm e2)) h147_167) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h147_167) (Eq.symm e)))))
          (fun e3 => (split5 c01247
            (fun e4 => (split5 c01357
              (fun e => (ne_of_lt (Eq.trans_lt e4 h024_035) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h024_135) e))
              (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h037_057) (Eq.symm e)))
              (fun e5 => (split5 c01347
                (fun e => (ne_of_lt (Eq.trans_lt e4 h024_034) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h024_134) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h047_057 e5) e))))))
            (fun e4 => (split5 c01357
              (fun e5 => (split5 c01257
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h124_125) e))
                (fun e6 => (split5 c12346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e1)) e6) h125_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h125_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h125_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h125_146) (Eq.symm e)))
                  (fun e7 => (split5 c01347
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e5)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
                    (fun e8 => (split5 c01367
                      (fun e => (ne_of_lt (Eq.trans_lt e5 h035_036) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h124_136) e))
                      (fun e9 => (split5 c01267
                        (fun e10 => (split5 c02346
                          (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_035 (Eq.symm e5)) e10) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h026_027 e1) e))
                          (fun e11 => (split5 c01346
                            (fun e12 => (split5 c01236
                              (fun e => (ne_of_lt (LT.lt.trans_eq h023_034 (Eq.symm e12)) (Eq.symm e)))
                              (fun e13 => (split5 c01245
                                (fun e14 => (split5 c01235
                                  (fun e => (ne_of_lt (LT.lt.trans_eq h023_024 (Eq.symm e14)) (Eq.symm e)))
                                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e13) e))
                                  (fun e15 => (split5 c01356
                                    (fun e => (ne_of_lt (Eq.trans_lt e12 h034_035) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt e12 h034_135) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e11 (Eq.symm e1)) e6) h125_135) e))
                                    (fun e16 => (split5 c01456
                                      (fun e => (ne_of_lt (Eq.trans_lt e12 h034_045) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e12 h034_145) e))
                                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e16) h135_145) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e16 h135_145) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e16 h135_146) e))))
                                    (fun e16 => (split5 c02456
                                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e5) h035_045) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e4) h124_245) e))
                                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h046_056 e16) (Eq.symm e9)) e0) h235_245) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e16 (Eq.symm e9)) e0) h235_245) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e16 h136_246) e))))))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e13) e12) h034_035) (Eq.symm e)))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e4) h124_125) e))))
                                (fun e => (ne_of_lt (LT.lt.trans_eq h015_017 e4) e))
                                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_026 (Eq.symm e10)) e4) e))
                                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e4) e5) h035_045) (Eq.symm e)))
                                (fun e14 => (split5 c01345
                                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e12) e))
                                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e12) h034_134) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e4) h124_134) e))
                                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e1)) e6) (Eq.symm e14)) (Eq.symm e)))
                                  (fun e => (ne_of_lt (Eq.trans_lt e14 h125_135) e))))))
                              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h123_124 (Eq.symm e4)) e10) (Eq.symm e)))
                              (fun e => (ne_of_lt (LT.lt.trans_eq h123_234 (Eq.symm e11)) (Eq.symm e)))
                              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e11 (Eq.symm e1)) e6) h125_126) e))))
                            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e4) h124_134) e))
                            (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e11)) (Eq.symm e)))
                            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e11)) h036_046) (Eq.symm e)))
                            (fun e12 => (split5 c01356
                              (fun e => (ne_of_lt (LT.lt.trans_eq h016_017 e5) e))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e4) h124_135) e))
                              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e11 (Eq.symm e1)) e6) h125_135) e))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_136 (Eq.symm e12)) h046_056) (Eq.symm e)))
                              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e12) h046_056) (Eq.symm e)))))))
                          (fun e11 => (split5 c01245
                            (fun e12 => (split5 c01236
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h023_024 (Eq.symm e12)) h015_016) (Eq.symm e)))
                              (fun e13 => (split5 c01345
                                (fun e => (ne_of_lt (Eq.trans_lt e12 h024_034) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e12 h024_134) e))
                                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e4) h124_134) e))
                                (fun e14 => (split5 c01235
                                  (fun e => (ne_of_lt (LT.lt.trans_eq h023_024 (Eq.symm e12)) (Eq.symm e)))
                                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e13) e))
                                  (fun e15 => (split5 c02345
                                    (fun e16 => (split5 c01456
                                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e13 (Eq.symm e15)) h025_045) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e13 h123_145) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e11 (Eq.symm e1)) e6) h125_145) e))
                                      (fun e17 => (split5 c02456
                                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e5) h035_045) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e4) h124_245) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt e11 h234_245) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt e17 h145_245) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt e17 h145_246) e))))
                                      (fun e17 => (split5 c01356
                                        (fun e => (ne_of_lt (LT.lt.trans_eq h016_017 e5) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt e13 h123_135) e))
                                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e11) (Eq.symm e1)) e6) h125_135) e))
                                        (fun e => (ne_of_lt (LT.lt.trans_eq h135_146 (Eq.symm e17)) (Eq.symm e)))
                                        (fun e => (ne_of_lt (LT.lt.trans_eq h136_146 (Eq.symm e17)) (Eq.symm e)))))))
                                    (fun e => (ne_of_lt (Eq.trans_lt e15 h123_234) e))
                                    (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e11) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt e14 h134_234) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt e14 h134_235) e))))
                                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e13) h016_017) e5) (Eq.symm e)))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e4) h124_125) e))))
                                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e11) (Eq.symm e1)) e6) h125_135) e))))
                              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h123_124 (Eq.symm e4)) e10) (Eq.symm e)))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h123_124 (Eq.symm e4)) e5) h035_036) (Eq.symm e)))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e11) (Eq.symm e1)) e6) h125_126) e))))
                            (fun e => (ne_of_lt (LT.lt.trans_eq h015_017 e4) e))
                            (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_026 (Eq.symm e10)) e4) e))
                            (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e4) e5) h035_045) (Eq.symm e)))
                            (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e11) (Eq.symm e1)) e6) e))))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e7) e))))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h124_126) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h125_126) e))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_136 (Eq.symm e9)) h037_067) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e0)) h037_067) (Eq.symm e)))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h136_137 (Eq.symm e8)) h047_067) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h047_067) (Eq.symm e)))))))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h037_057) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e0)) h037_057) (Eq.symm e)))))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h124_135) e))
              (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h037_057) (Eq.symm e)))
              (fun e5 => (split5 c01347
                (fun e6 => (split5 c01367
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h034_036) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e4 h124_136) e))
                  (fun e7 => (split5 c01457
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h034_045) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h124_145) e))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e6) h034_045) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h016_047 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h046_047 e8) e))
                      (fun e9 => (split5 c03456
                        (fun e10 => (split5 c02456
                          (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e10) e))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_027 e1) h234_245) e))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_047 e8) h145_245) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e9 h145_245) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e9 h145_246) e))))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_037 e0) h235_345) e))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_047 e8) h145_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h145_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h145_346) e))))
                      (fun e9 => (split5 c01467
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h034_046) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h124_146) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e8 h145_146) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e9) h056_067) (Eq.symm e)))
                        (fun e10 => (split5 c01356
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e6) h034_035) e))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e4) h124_135) e))
                          (fun e11 => (split5 c01346
                            (fun e => (ne_of_lt (LT.lt.trans_eq h016_017 e6) e))
                            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e4) h124_134) e))
                            (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e11)) (Eq.symm e)))
                            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e11)) h036_046) (Eq.symm e)))
                            (fun e12 => (split5 c02467
                              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h027_037 e7) (Eq.symm e12)) e))
                              (fun e => (ne_of_lt (Eq.trans_lt e1 h234_246) e))
                              (fun e => (ne_of_lt (Eq.trans_lt e8 h145_246) e))
                              (fun e13 => (split5 c02567
                                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h027_037 e7) (Eq.symm e12)) h046_056) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e1 h234_256) e))
                                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h057_067 e13) h246_256) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e13 h246_256) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e10 h147_257) e))))
                              (fun e => (ne_of_lt (Eq.trans_lt e10 h147_247) e))))))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h135_146 (Eq.symm e9)) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h136_146 (Eq.symm e9)) (Eq.symm e)))))))))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e6) h034_045) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h016_057 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h046_057 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h056_057 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_057 e8) h145_146) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h137_147) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h136_137 (Eq.symm e5)) h057_067) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h057_067) (Eq.symm e)))))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h124_134) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h047_057 e5) e))))))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e1)) h027_047) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e0)) h037_047) (Eq.symm e)))))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h037_137) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h037_157) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h147_157) (Eq.symm e)))))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h037_047) (Eq.symm e)))
      (fun e1 => (split5 c02367
        (fun e2 => (split5 c01367
          (fun e => (ne_of_lt (LT.lt.trans_eq h017_027 e2) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e2) h036_136) e))
          (fun e3 => (split5 c01357
            (fun e4 => (split5 c01347
              (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e4)) (Eq.symm e)))
              (fun e5 => (split5 c01247
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_134 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_134 (Eq.symm e5)) h017_027) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_237 (Eq.symm e1)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h127_237 (Eq.symm e1)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_136 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_237 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h137_237 (Eq.symm e1)) (Eq.symm e)))))
            (fun e4 => (split5 c01247
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_135 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_135 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e4)) h017_027) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_237 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h127_237 (Eq.symm e1)) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans_eq h135_136 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_136 (Eq.symm e3)) h037_057) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h137_237 (Eq.symm e1)) h047_057) (Eq.symm e)))))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h136_237 (Eq.symm e1)) h047_067) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h137_237 (Eq.symm e1)) h047_067) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e0) h235_236) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_236) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h236_237 (Eq.symm e1)) h047_067) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h047_067) (Eq.symm e)))))))
    (fun e0 => (split5 c02356
      (fun e1 => (split5 c02456
        (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h035_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_057 e0) h235_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_057 e0) h235_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_057 e0) h235_246) e))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h026_057 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans_eq h036_057 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans_eq h056_057 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_057 e0) h235_236) e))))
    (fun e0 => (split5 c01367
      (fun e1 => (split5 c01357
        (fun e => (ne_of_lt (LT.lt.trans_eq h035_036 (Eq.symm e1)) (Eq.symm e)))
        (fun e2 => (split5 c01257
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_036 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e2)) h017_027) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_237 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h127_237 (Eq.symm e0)) (Eq.symm e)))))
        (fun e2 => (split5 c02367
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e1) h017_027) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e2) h135_236) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h135_236) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h236_237 (Eq.symm e0)) h057_067) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h057_067) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h135_237 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h137_237 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c01357
        (fun e => (ne_of_lt (LT.lt.trans_eq h035_136 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h135_136 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_136 (Eq.symm e1)) h017_037) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h135_237 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h137_237 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c02367
        (fun e2 => (split5 c01357
          (fun e3 => (split5 c01257
            (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e3)) (Eq.symm e)))
            (fun e4 => (split5 c01237
              (fun e => (ne_of_lt (LT.lt.trans_eq h023_035 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h123_125 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h123_125 (Eq.symm e4)) h017_027) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h123_136 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01247
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e4)) h017_027) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e4)) h017_047) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h037_047) (Eq.symm e)))))))
            (fun e4 => (split5 c01267
              (fun e5 => (split5 c01237
                (fun e => (ne_of_lt (LT.lt.trans_eq h023_026 (Eq.symm e5)) (Eq.symm e)))
                (fun e6 => (split5 c01234
                  (fun e7 => (split5 c01247
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_026 (Eq.symm e5)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h123_124) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e4)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e4)) h027_047) (Eq.symm e)))
                    (fun e8 => (split5 c01347
                      (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e3)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h123_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h134_136 (Eq.symm e1)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_136 (Eq.symm e1)) h037_047) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h127_137) e))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h014_017 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h024_026 (Eq.symm e5)) e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_035 (Eq.symm e3)) e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h034_035 (Eq.symm e3)) e6) h123_124) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h123_125 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h123_136 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01247
                  (fun e => (ne_of_lt (LT.lt.trans_eq h024_026 (Eq.symm e5)) (Eq.symm e)))
                  (fun e7 => (split5 c01347
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e3)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_136 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_136 (Eq.symm e1)) h037_047) (Eq.symm e)))
                    (fun e8 => (split5 c12357
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h135_136 (Eq.symm e1)) e6) (Eq.symm e)))
                      (fun e9 => (split5 c02347
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_036 (Eq.symm e2)) (Eq.symm e)))
                        (fun e10 => (split5 c12346
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e10)) e4) h125_126) (Eq.symm e)))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e4) h125_126) (Eq.symm e)))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e2) h036_136) (Eq.symm e)))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e10) e2) h036_146) (Eq.symm e)))
                          (fun e11 => (split5 c12347
                            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e9)) (Eq.symm e)))
                            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h027_127) (Eq.symm e)))
                            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h027_137) (Eq.symm e)))
                            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h027_147) (Eq.symm e)))
                            (fun e12 => (split5 c01467
                              (fun e => (ne_of_lt (Eq.trans_lt e3 h035_046) e))
                              (fun e => (ne_of_lt (Eq.trans_lt e3 h035_146) e))
                              (fun e13 => (split5 c02467
                                (fun e => (ne_of_lt (Eq.trans_lt e2 h036_046) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e2 h036_246) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e13 h146_246) e))
                                (fun e14 => (split5 c02567
                                  (fun e => (ne_of_lt (Eq.trans_lt e2 h036_056) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt e2 h036_256) e))
                                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h057_067 e14) h246_256) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt e14 h246_256) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt e14 h246_257) e))))
                                (fun e14 => (split5 c12467
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h136_146) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt e9 h235_246) e))
                                  (fun e15 => (split5 c02567
                                    (fun e => (ne_of_lt (Eq.trans_lt e2 h036_056) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt e2 h036_256) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.trans e0 (Eq.symm e12)) e15) h246_256) e))
                                    (fun e16 => (split5 c04567
                                      (fun e17 => (split5 c01356
                                        (fun e => (ne_of_lt (LT.lt.trans_eq h016_017 e3) e))
                                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e3) h035_135) e))
                                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e2) e4) h125_135) e))
                                        (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h135_137 (Eq.symm e8)) e17) (Eq.symm e)))
                                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e1) h037_047) e17) (Eq.symm e)))))
                                      (fun e => (ne_of_lt (Eq.trans_lt e13 h146_456) e))
                                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h057_067 e16) h256_456) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e16 h256_456) e))
                                      (fun e => (ne_of_lt (Eq.trans_lt e14 h247_457) e))))
                                    (fun e => (ne_of_lt (Eq.trans_lt e14 h247_257) e))))
                                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h246_247 (Eq.symm e14)) h067_167) (Eq.symm e)))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e14) h067_167) (Eq.symm e)))))))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e11 h236_237) (Eq.symm e0)) h057_067) (Eq.symm e)))
                              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e12 (Eq.symm e0)) h057_067) (Eq.symm e)))))))))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h234_235 (Eq.symm e9)) (Eq.symm e6)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h234_235 (Eq.symm e9)) (Eq.symm e6)) h037_047) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e8 h137_237) e))))
                      (fun e9 => (split5 c02467
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h036_046) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h036_246) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e9) h235_246) e))
                        (fun e10 => (split5 c02567
                          (fun e => (ne_of_lt (Eq.trans_lt e2 h036_056) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e2 h036_256) e))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h057_067 e10) h246_256) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h246_256) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h246_257) e))))
                        (fun e10 => (split5 c12467
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h136_146) e))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h136_246) e))
                          (fun e11 => (split5 c01467
                            (fun e => (ne_of_lt (Eq.trans_lt e3 h035_046) e))
                            (fun e => (ne_of_lt (Eq.trans_lt e3 h035_146) e))
                            (fun e12 => (split5 c01457
                              (fun e => (ne_of_lt (Eq.trans_lt e3 h035_045) e))
                              (fun e => (ne_of_lt (Eq.trans_lt e3 h035_145) e))
                              (fun e => (ne_of_lt (LT.lt.trans_eq h145_146 (Eq.symm e12)) (Eq.symm e)))
                              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_146 (Eq.symm e12)) h047_057) (Eq.symm e)))
                              (fun e13 => (split5 c02567
                                (fun e => (ne_of_lt (Eq.trans_lt e2 h036_056) e))
                                (fun e => (ne_of_lt (Eq.trans_lt e2 h036_256) e))
                                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e13 e11) h246_256) e))
                                (fun e14 => (split5 c02456
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e3) h035_045) e))
                                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e3) h035_245) e))
                                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h046_047 e8) e9) h235_245) e))
                                  (fun e15 => (split5 c01356
                                    (fun e => (ne_of_lt (LT.lt.trans_eq h016_017 e3) e))
                                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_017 e3) h035_135) e))
                                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e2) e4) h125_135) e))
                                    (fun e => (ne_of_lt (LT.lt.trans_eq h135_245 (Eq.symm e15)) (Eq.symm e)))
                                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h136_137 e9) h235_245) (Eq.symm e15)) (Eq.symm e)))))
                                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h056_057 e13) e11) e))))
                                (fun e => (ne_of_lt (Eq.trans_lt e10 h247_257) e))))))
                            (fun e => (ne_of_lt (LT.lt.trans_eq h146_247 (Eq.symm e10)) (Eq.symm e)))
                            (fun e => (ne_of_lt (LT.lt.trans_eq h147_247 (Eq.symm e10)) (Eq.symm e)))))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h246_247 (Eq.symm e10)) h067_167) (Eq.symm e)))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h067_167) (Eq.symm e)))))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_237 (Eq.symm e0)) h057_157) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h057_157) (Eq.symm e)))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e4)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e4)) h027_047) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h037_047) (Eq.symm e)))))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_027 e4) h125_126) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h125_126) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_136 (Eq.symm e1)) h037_067) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h127_237 (Eq.symm e0)) h057_067) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans_eq h125_237 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h127_237 (Eq.symm e0)) (Eq.symm e)))))
          (fun e3 => (split5 c01257
            (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e3)) h017_027) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h125_237 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h127_237 (Eq.symm e0)) (Eq.symm e)))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h135_136 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h135_237 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h137_237 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e1) h136_236) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h136_236) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h236_237 (Eq.symm e0)) h057_067) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h057_067) (Eq.symm e)))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h136_237 (Eq.symm e0)) h057_067) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h137_237 (Eq.symm e0)) h057_067) (Eq.symm e))))))
end OrderedRainbow

namespace HyperbolaEight
lemma rotate (x y z : ℝ) : (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) x y z = (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) y z x := by
  dsimp only
  congr 1 <;> ring


set_option maxHeartbeats 1000000 in
lemma model {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4 * (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2) =
    (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (a^2) (b^2) (c^2) := by
  dsimp only
  field_simp
  ring

lemma chord {a b h k u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (p : (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a h k = (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) b h k) (q : (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a u v = (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) b u v) :
    (h-u)*a*b = k-v := by
  have t : (a-b)*((h-u)*a*b-(k-v)) = 0 := by
    calc _ = -(a*b)/2 * (((fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a h k - (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) b h k) - ((fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a u v - (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) b u v)) := by
              dsimp only
              field_simp
              ring
         _ = 0 := by rw [p,q]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ab))

lemma radius {a b c h k R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a h k = R) (eb : (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) b h k = R) (ec : (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) c h k = R) :
    4*R = (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (a^2) (b^2) (c^2) := by
  let u := (a+b+c+(a*b*c)⁻¹)/2
  let v := (a⁻¹+b⁻¹+c⁻¹+a*b*c)/2
  have A : 4 * (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) a u v = (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (a^2) (b^2) (c^2) := model ha hb hc
  have B := model hb hc ha
  have C := model hc ha hb
  rw [show (b+c+a+(b*c*a)⁻¹)/2 = u from by unfold u; ring,
      show (b⁻¹+c⁻¹+a⁻¹+b*c*a)/2 = v from by unfold v; ring,
      ← rotate (a^2) (b^2) (c^2)] at B
  rw [show (c+a+b+(c*a*b)⁻¹)/2 = u from by unfold u; ring,
      show (c⁻¹+a⁻¹+b⁻¹+c*a*b)/2 = v from by unfold v; ring,
      rotate (c^2) (a^2) (b^2)] at C
  have d := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hb ab (ea.trans eb.symm) (by linarith)
  have e := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hc ac (ea.trans ec.symm) (by linarith)
  have hu : h = u := by
    have : (h-u)*(a*(b-c)) = 0 := by linear_combination d - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr bc)))
  have kv : k = v := by rw [hu] at d; linarith
  rw [← ea,hu,kv,A]
end HyperbolaEight

open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1500000 in
lemma of_ordered {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 8, p i ∈ X)
    (inj : ∀ i j, i < j → j < 8 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (mono : (∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 8 ∧ d < e ∧ e < g ∧ g < 8 ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g)) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 8 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := OrderedRainbow.eight f mono
  obtain ⟨col,track,-⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 8 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : ([f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))

end HyperbolaEight

namespace HyperbolaEight
lemma half {α : Type*} (S : Finset α) (P : α → Prop) {n : ℕ} (h : 2*n ≤ S.card+1) :
    ∃ T ⊆ S, n ≤ T.card ∧ ((∀ x ∈ T, P x) ∨ (∀ x ∈ T, ¬ P x)) := by
  have all := card_filter_add_card_filter_not (s := S) P
  by_cases ok : n ≤ (S.filter P).card
  · exact ⟨_, filter_subset _ _, ok, Or.inl fun _ hx => (mem_filter.mp hx).2⟩
  · exact ⟨S.filter (fun x => ¬ P x), filter_subset _ _, by omega,
      Or.inr fun _ hx => (mem_filter.mp hx).2⟩


lemma step4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : 1 < x*u*y*z) : (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) x y z < (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) u y z := by
  have up : 0 < u := xp.trans hu
  have D : (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) u y z - (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    dsimp only
    field_simp
    ring
  apply sub_pos.mp
  rw [D]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)


set_option maxHeartbeats 1200000 in
lemma increasing4 (q : ℕ → ℝ) (pos : ∀ i < 8, 0 < q i)
    (lt : ∀ i j, i < j → j < 8 → q i < q j)
    (start : 1 < q 0*q 1*q 2*q 3) :
    (∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 8 ∧ d < e ∧ e < g ∧ g < 8 ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q b) (q c) < (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q d) (q e) (q g)) := by
  have wk : ∀ i j, i ≤ j → j < 8 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 8 → 1 < q i*q j*q k*q l := by
    intro i j k l a b c d
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p3 := pos 3 (by decide)
    exact start.trans_le (mul_le_mul (mul_le_mul (mul_le_mul (wk 0 i (by omega) (by omega))
      (wk 1 j (by omega) (by omega)) p1.le (pos i (by omega)).le)
      (wk 2 k (by omega) (by omega)) p2.le (mul_pos (pos i (by omega)) (pos j (by omega))).le)
      (wk 3 l (by omega) d) p3.le
      (mul_pos (mul_pos (pos i (by omega)) (pos j (by omega))) (pos k (by omega))).le)
  intro a b c d e g H
  have A : c = g ∨ (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q b) (q c) < (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega) using 1
    ring
  have B : b = e ∨ (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q b) (q g) < (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega) using 1
    ring
  have C : a = d ∨ (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q a) (q e) (q g) < (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega)))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C

lemma ordered13 (S : Finset ℝ²) (t : ℝ² → ℝ) (card : 25 ≤ S.card)
    (inj : Set.InjOn t (S : Set ℝ²)) :
    ∃ p : ℕ → ℝ², (∀ i < 13, p i ∈ S) ∧
      (∀ i j, i < j → j < 13 → (t (p i))^2 < (t (p j))^2) := by
  obtain ⟨T,ts,ht,sign⟩ := half S (fun x => 0 ≤ t x) (n:=13) (by omega)
  let v := fun x => (t x)^2
  have hi : Set.InjOn v (T : Set ℝ²) := by
    intro a ha b hb eq
    apply inj (ts ha) (ts hb)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact e
    · rcases sign with s|s <;> linarith [s a ha,s b hb]
  have big : 13 ≤ (T.image v).card := by rwa [card_image_of_injOn hi]
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin 13, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < 13 then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using ts (bt ⟨i,h⟩),?_⟩
  intro i j ij j13
  have i13 := ij.trans j13
  change v (p i) < v (p j)
  simp only [p, dif_pos i13, dif_pos j13, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,i13⟩ : Fin 13) < ⟨j,j13⟩ from ij)



set_option maxHeartbeats 1200000 in
theorem selected {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (ps : ∀ i < 8, p i ∈ X) (t : ℝ² → ℝ) (A : ℝ)
    (nz0 : ∀ i < 8, t (p i) ≠ 0)
    (lt : ∀ i j, i < j → j < 8 → (t (p i))^2 < (t (p j))^2)
    (start : 1 < (t (p 0))^2*(t (p 1))^2*(t (p 2))^2*(t (p 3))^2)
    (metric : ∀ z : ℝ², ∃ h k : ℝ, ∀ i < 8, (fun x h k : ℝ => (x-h)^2+(x⁻¹-k)^2) (t (p i)) h k = A*dist (p i) z^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let q := fun i => (t (p i))^2
  have ne : ∀ i j, i < j → j < 8 → t (p i) ≠ t (p j) :=
    fun i j ij j8 e => (lt i j ij j8).ne (congrArg (fun z : ℝ => z^2) e)
  refine of_ordered gp p ps (fun i j ij j8 e => ne i j ij j8 (congrArg t e))
    (fun i j k => (fun x y z : ℝ => (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)) (q i) (q j) (q k))
    (increasing4 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt start)
    (fun r => 4*(A*r^2)) ?_
  intro i j k ij jk k8 r circ
  obtain ⟨o,ho⟩ := circ
  obtain ⟨h,l,metric'⟩ := metric o
  symm
  apply radius (h:=h) (k:=l) (nz0 i (by omega)) (nz0 j (by omega)) (nz0 k k8)
    (ne i j ij (by omega)) (ne i k (ij.trans jk) k8) (ne j k jk k8)
  · rw [metric' i (by omega),ho _ (by simp)]
  · rw [metric' j (by omega),ho _ (by simp)]
  · rw [metric' k k8,ho _ (by simp)]

end HyperbolaEight

namespace HyperbolaEight

set_option maxHeartbeats 1600000 in
lemma normalized25 {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 25 ≤ S.card) (u v : ℝ² → ℝ) {A : ℝ} (pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  have inj : Set.InjOn u (S : Set ℝ²) := by
    intro a ha b hb eq
    have e := iso a b
    rw [← inv a ha,← inv b hb,eq,sub_self,sub_self] at e
    norm_num at e
    exact e.resolve_left pos.ne'
  obtain ⟨p,ps,lt⟩ := ordered13 S u card inj
  let q := fun i => (u (p i))^2
  have un : ∀ i < 13, u (p i) ≠ 0 := fun i hi => left_ne_zero_of_mul ((hyp _ (ps i hi)).trans_ne one_ne_zero)
  have qp : ∀ i < 13, 0 < q i := fun i h => sq_pos_of_ne_zero (un i h)
  have eqv : ∀ i < 13, (v (p i))^2 = (q i)⁻¹ := by
    intro i hi
    rw [← inv _ (ps i hi),inv_pow]
  by_cases high : 1 < q 5*q 6*q 7*q 8
  · refine selected gp (fun i => p (i+5)) (fun i h => sx (ps _ (by omega))) u A
      (fun i h => un _ (by omega)) (fun i j ij j8 => lt _ _ (by omega) (by omega)) high ?_
    intro z
    refine ⟨u z,v z,?_⟩
    intro i hi
    dsimp only
    rw [inv _ (ps (i+5) (by omega)),iso]
  · have low : q 4*q 5*q 6*q 7 < 1 := by
      have h : q 4 < q 8 := lt _ _ (by decide) (by decide)
      have z : 0 < q 5*q 6*q 7 := mul_pos (mul_pos (qp 5 (by decide)) (qp 6 (by decide))) (qp 7 (by decide))
      linarith [mul_lt_mul_of_pos_right h z]
    refine selected gp (fun i => p (7-i)) (fun i h => sx (ps _ (by omega))) v A
      (fun i h => right_ne_zero_of_mul ((hyp _ (ps (7-i) (by omega))).trans_ne one_ne_zero)) ?_ ?_ ?_
    · intro i j ij j8
      rw [eqv _ (by omega),eqv _ (by omega)]
      exact (inv_lt_inv₀ (qp _ (by omega)) (qp _ (by omega))).mpr
        (lt (7-j) (7-i) (by omega) (by omega))
    · change 1 < (v (p 7))^2*(v (p 6))^2*(v (p 5))^2*(v (p 4))^2
      rw [eqv 7 (by decide),eqv 6 (by decide),eqv 5 (by decide),eqv 4 (by decide),
        ← mul_inv_rev,← mul_inv_rev,← mul_inv_rev,← mul_assoc,← mul_assoc]
      have zp := mul_pos (mul_pos (mul_pos (qp 4 (by decide)) (qp 5 (by decide))) (qp 6 (by decide))) (qp 7 (by decide))
      exact (one_lt_inv₀ zp).mpr low
    · intro z
      refine ⟨v z,u z,?_⟩
      intro i hi
      dsimp only
      rw [← inv _ (ps (7-i) (by omega)),inv_inv,inv _ (ps (7-i) (by omega)),add_comm,iso]

lemma scaled25 {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 25 ≤ S.card) (u v : ℝ² → ℝ) {D K : ℝ}
    (pos : 0 < D) (nk : K ≠ 0)
    (hyp : ∀ x ∈ S, u x * v x = K)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = D*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,prod,ab⟩ : ∃ a b : ℝ, a*b = K ∧ a^2 = b^2 := by
    rcases lt_or_gt_of_ne nk with h|h
    · refine ⟨Real.sqrt (-K),-Real.sqrt (-K),?_,by ring⟩
      rw [mul_neg,← sq,Real.sq_sqrt (by linarith),neg_neg]
    · exact ⟨Real.sqrt K,Real.sqrt K,by rw [← sq,Real.sq_sqrt h.le],rfl⟩
  have na : a ≠ 0 := left_ne_zero_of_mul (prod.trans_ne nk)
  have nb : b ≠ 0 := right_ne_zero_of_mul (prod.trans_ne nk)
  refine normalized25 gp sx card (fun x => u x/a) (fun x => v x/b)
    (A:=D/a^2) (by positivity) ?_ ?_
  · intro x hx
    rw [div_mul_div_comm,hyp x hx,prod,div_self nk]
  · intro x y
    rw [← sub_div,← sub_div, div_pow,div_pow,← ab,← add_div,iso]
    ring

lemma factor {A B C : ℝ} (nd : A^2+B^2 ≠ 0) :
    ∃ u v K : ℝ, 0 < u^2+v^2 ∧ ∀ x y : ℝ, A*(x^2-y^2)+B*(2*x*y)=C →
      (u*x+v*y)*(v*x-u*y)=K := by
  rcases eq_or_ne A 0 with rfl | h
  · have bn : B ≠ 0 := by intro h; rw [h] at nd; norm_num at nd
    refine ⟨0,1,C/(2*B),by norm_num,?_⟩
    intro x y eq
    apply (eq_div_iff (by positivity : (2:ℝ)*B ≠ 0)).mpr
    linear_combination eq
  · let v := B + Real.sqrt (A^2+B^2)
    have vv : v^2 - A^2 = 2*B*v := by
      unfold v
      nlinarith [Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)]
    refine ⟨A,v,v*C,by positivity,?_⟩
    intro x y eq
    linear_combination v*eq + x*y*vv

set_option maxHeartbeats 1500000 in
theorem rectangular25 {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 25 ≤ S.card) (M : ℝ²) (A B C : ℝ)
    (nd : A^2+B^2 ≠ 0)
    (onCurve : ∀ p ∈ S, A*((4*p 0-M 0)^2-(4*p 1-M 1)^2)+B*(2*(4*p 0-M 0)*(4*p 1-M 1)) = C) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,v,K,pos,f⟩ := factor (C:=C) nd
  let U := fun p : ℝ² => u*(4*p 0-M 0)+v*(4*p 1-M 1)
  let V := fun p : ℝ² => v*(4*p 0-M 0)-u*(4*p 1-M 1)
  have hyp : ∀ x ∈ S, U x * V x = K := fun x hx => f _ _ (onCurve x hx)
  have nk : K ≠ 0 := by
    intro k0
    have lu := OMA.CircumradiusHyperbola.collinear_le_two gp.1
      (α:=4*u) (β:=4*v) (γ:=-(u*M 0+v*M 1)) (by nlinarith)
    have lv := OMA.CircumradiusHyperbola.collinear_le_two gp.1
      (α:=4*v) (β:=-(4*u)) (γ:=u*M 1-v*M 0) (by nlinarith)
    have sub : S ⊆ (X.filter (fun p => 4*u*p 0 + 4*v*p 1 + -(u*M 0+v*M 1) = 0)) ∪
        (X.filter (fun p => 4*v*p 0 + -(4*u)*p 1 + (u*M 1-v*M 0) = 0)) := by
      intro x hx
      rcases mul_eq_zero.mp ((hyp x hx).trans k0) with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨sx hx,by unfold U at g; linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨sx hx,by unfold V at g; linarith⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  refine scaled25 gp sx card U V (D:=16*(u^2+v^2)) (by positivity) nk hyp ?_
  intro x y
  unfold U V
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  ring
end HyperbolaEight


namespace ConicBudget

lemma three_sets {A B C X : Finset ℝ²} (hA : A ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) :
    A.card + B.card + C.card ≤ X.card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  have h3 : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x hx
    simp only [mem_inter, mem_union] at hx ⊢
    tauto
  have h4 := card_le_card h3
  have h5 := card_union_le (A ∩ C) (B ∩ C)
  have h7 := card_le_card (union_subset (union_subset hA hB) hC)
  omega


lemma cost_pair (m n : ℕ) (lo : 17 ≤ m) (lo' : 17 ≤ n)
    (hi : m ≤ 24) (hi' : n ≤ 24) (both : m+n ≤ 41) :
    (4*m-66)*(m/2).choose 2 + (4*n-66)*(n/2).choose 2 ≤ 2036 := by
  interval_cases m <;> interval_cases n <;> first | decide | omega

set_option maxHeartbeats 2200000 in
theorem envelope {X : Finset ℝ²} (size : X.card = 37)
    (P : Finset (Finset ℝ²)) (ap : Finset ℝ² → ℕ) (F : Finset ℝ² → Finset ℝ²)
    (sx : ∀ Q ∈ P, F Q ⊆ X)
    (fit : ∀ Q ∈ P, ap Q + 4 ≤ (F Q).card)
    (cap : ∀ Q ∈ P, (F Q).card ≤ 24)
    (apart : ∀ Q ∈ P, ∀ T ∈ P, F Q ≠ F T → (F Q ∩ F T).card ≤ 4)
    (fib : ∀ Q ∈ P, (P.filter (fun T => F T = F Q)).card ≤ ((F Q).card / 2).choose 2) :
    4 * P.sum ap ≤ 50 * P.card + 2036 := by
  let R := P.filter (fun Q => 13 ≤ ap Q)
  let L := P.filter (fun Q => ¬13 ≤ ap Q)
  have split : P.sum ap = R.sum ap + L.sum ap := (sum_filter_add_sum_filter_not P _ ap).symm
  have cards : R.card + L.card = P.card := card_filter_add_card_filter_not _
  have low : L.sum ap ≤ L.card*12 := by
    have := sum_le_card_nsmul L ap 12 (fun Q hQ => by
      have h : ¬13 ≤ ap Q := (mem_filter.mp hQ).2
      omega)
    simpa only [smul_eq_mul] using this
  have rp : R ⊆ P := filter_subset _ _
  have big : ∀ Q ∈ R, 17 ≤ (F Q).card := by
    intro Q h
    exact le_trans (Nat.add_le_add_right (show 13 ≤ ap Q from (mem_filter.mp h).2) 4) (fit Q (rp h))
  have gain (Q : Finset ℝ²) (hQ : Q ∈ R) (D : Finset (Finset ℝ²))
      (dr : D ⊆ R) (same : ∀ T ∈ D, F T = F Q) :
      4*D.sum ap ≤ 50*D.card+(4*(F Q).card-66)*((F Q).card/2).choose 2 := by
    have le : D.card ≤ ((F Q).card/2).choose 2 := by
      exact (card_le_card (show D ⊆ P.filter (fun T => F T = F Q) from
        fun t ht => mem_filter.mpr ⟨rp (dr ht),same t ht⟩)).trans (fib Q (rp hQ))
    calc
      _ = ∑ T ∈ D, 4*ap T := by rw [mul_sum]
      _ ≤ ∑ _T ∈ D, (50 + (4*(F Q).card-66)) := by
        apply sum_le_sum
        intro T ht
        have z := fit T (rp (dr ht))
        rw [same T ht] at z
        omega
      _ = 50*D.card+(4*(F Q).card-66)*D.card := by rw [sum_const,smul_eq_mul];ring
      _ ≤ _ := by gcongr
  by_cases hR : R.Nonempty
  · obtain ⟨U,hu⟩ := hR
    have bu := big U hu
    have cu := cap U (rp hu)
    by_cases same : ∀ T ∈ R, F T = F U
    · have g := gain U hu R (Subset.refl _) same
      have c := cost_pair (F U).card 17 bu (by decide) cu (by decide) (by omega)
      omega
    · push Not at same
      obtain ⟨V,hv,nv⟩ := same
      have bv := big V hv
      have cv := cap V (rp hv)
      have uv := apart U (rp hu) V (rp hv) (Ne.symm nv)
      have sizes : (F U).card + (F V).card ≤ 41 := by
        have := card_union_add_card_inter (F U) (F V)
        have := card_le_card (union_subset (sx U (rp hu)) (sx V (rp hv)))
        omega
      have c := cost_pair _ _ bu bv cu cv sizes
      let A := R.filter (fun T => F T = F U)
      let B := R.filter (fun T => ¬ F T = F U)
      have split2 : R.sum ap = A.sum ap + B.sum ap := (sum_filter_add_sum_filter_not R _ ap).symm
      have cards2 : A.card + B.card = R.card := card_filter_add_card_filter_not _
      have ga := gain U hu A (filter_subset _ _) fun _ h => (mem_filter.mp h).2
      have gb : 4*B.sum ap ≤ 50*B.card+(4*(F V).card-66)*((F V).card/2).choose 2 := by
        refine gain V hv B (filter_subset _ _) ?_
        intro T hT
        obtain ⟨ht,nt⟩ := mem_filter.mp hT
        by_contra contra
        have bt := big T ht
        have tu := apart T (rp ht) U (rp hu) nt
        have tv := apart T (rp ht) V (rp hv) contra
        have z := three_sets (sx T (rp ht)) (sx U (rp hu)) (sx V (rp hv))
        omega
      omega
  · have z : R = ∅ := not_nonempty_iff_eq_empty.mp hR
    rw [z,sum_empty] at split
    omega
end ConicBudget


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The combinatorial four-cycle count. Each base has at least four ordered equal-face pairs. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
    45288 + 19 * Def' + 50 * P.card ≤ 4 * P.sum ap + EX

/-- Assign each base its full conic section in X. Distinct sections meet in at most four points.
Within a section the bases are unions of two disjoint pairs sharing a midpoint. -/
def H2 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  ∃ F : Finset ℝ² → Finset ℝ²,
    (∀ Q ∈ P, F Q ⊆ X ∧ ap Q + 4 ≤ (F Q).card ∧
      (let S := F Q; ∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C)) ∧
    (∀ Q ∈ P, ∀ T ∈ P, F Q ≠ F T → (F Q ∩ F T).card ≤ 4) ∧
    (∀ Q ∈ P, (P.filter (fun T => F T = F Q)).card ≤ ((F Q).card / 2).choose 2)

/-- Only the high-excess case remains, with at most 24 points on every rectangular hyperbola. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ a ∈ X, let F (r : ℝ) := (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r))
  ∀ (s : ℝ), 13 ≤ (F s).card → ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  (∃ r ∈ C, OnCircleOfRadius (insert a D) r) →
  ∀ r ∈ insert s C, ∀ Q ⊆ X, Q.card = 4 → a ∈ Q →
  (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
  let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬ OnCircleOfRadius (insert b P) r)
  396 ≤ G.card →
  (∀ q₀ ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
    ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, x ≠ y → ∀ c : ℝ,
      ¬ (OnCircleOfRadius {q₀, x, y} c ∧ OnCircleOfRadius {q₁, x, y} c ∧ OnCircleOfRadius {q₂, x, y} c)) →
  249 ≤ (G.filter (fun P => ¬ ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂ ∈ Q.powersetCard 2, Disjoint B₁ B₂ ∧
    ∃ x y, P = {x, y} ∧ x ≠ y ∧
      (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
      (∃ c₂, ∀ v ∈ B₂, OnCircleOfRadius {v, x, y} c₂))).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1.H4 := by
  intro count supports core X size gp EX D _h0 hd hull
  by_cases done : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
  · intro a ha F s hs B hb C hC hc hw r hr Q qx q4 aq hq hs' G hg ho he
    exact done
  have cap : ∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24 := by
    rintro S sx ⟨M,A,B,C,nd,onC⟩
    by_contra! large
    exact done (HyperbolaEight.rectangular25 gp sx large M A B C nd onC)
  let apex := fun Q : Finset ℝ² => X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁,b₂,b₃,b₄} ∧
      OnCircleOfRadius {a,b₁,b₂} r ∧ OnCircleOfRadius {a,b₂,b₃} r ∧
      OnCircleOfRadius {a,b₃,b₄} r ∧ OnCircleOfRadius {a,b₄,b₁} r)
  let P := (X.powersetCard 4).filter (fun Q => (apex Q).Nonempty)
  let ap := fun Q => (apex Q).card
  have lower : 45288 + 19 * D + 50 * P.card ≤ 4 * P.sum ap + EX :=
    (count X size gp).resolve_left done
  obtain ⟨F,fit,apart,fib⟩ := supports X gp
  have upper := ConicBudget.envelope size P ap F
    (fun Q h => (fit Q h).1) (fun Q h => (fit Q h).2.1)
    (fun Q h => cap (F Q) (fit Q h).1 (fit Q h).2.2) apart fib
  exact core X size gp (show 43252 + 19 * D ≤ EX by omega) cap hd hull

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
