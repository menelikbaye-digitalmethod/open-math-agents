import Mathlib
/-! # Strange invocation of Shapiro's lemma
https://mathoverflow.net/questions/190833

Represent ℚ[G]-modules by their left representations, turning a left module into a right one by inversion when needed. Put T = M ⊗[ℚ] N. We present the iterated balanced tensor on the left as the direct sum of copies of T indexed by the group-ring basis G, modulo both balancing relations. Writing [g,t] for a single, the inner balance (trivial H action on ℚ) gives [hg,t]=[g,t]. The outer balance (diagonal right action on the factor containing M) gives [gk,t]=[g,k•t], with k acting diagonally on T. Indeed, for t = m ⊗ n, the outer balance reads [gk,(k⁻¹•m) ⊗ n]=[g,m ⊗ (k•n)], and one may replace m by k•m. On the right, balancing M against N over ℚ[H] gives precisely the diagonal H-coinvariants of T, by the same change of variables. The group elements span the group rings, so balancing on them suffices.
-/
namespace OMA.S_mo_190833
universe u v w
variable {G : Type u} {M : Type v} {N : Type w} [Group G] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
abbrev T (M : Type v) (N : Type w) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] := TensorProduct ℚ M N
noncomputable def diag (a : Representation ℚ G M) (b : Representation ℚ G N) (g : G) : T M N →ₗ[ℚ] T M N := TensorProduct.map (a g) (b g)
inductive LRel (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) : (G →₀ T M N) → Prop where
  | inner (h : H) (g : G) (t : T M N) : LRel H a b (Finsupp.single (h.val*g) t - Finsupp.single g t)
  | outer (g k : G) (t : T M N) : LRel H a b (Finsupp.single (g*k) t - Finsupp.single g (diag a b k t))
noncomputable def LS (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) := Submodule.span ℚ (LRel H a b)
def RS (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) := Submodule.span ℚ {x | ∃ (h : H) (t : T M N), x = diag a b h.val t - t}
theorem main : ∀ (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N), ∃ e : ((G →₀ T M N) ⧸ LS H a b) ≃ₗ[ℚ] (T M N ⧸ RS H a b), ∀ g t, e ((LS H a b).mkQ (Finsupp.single g t)) = (RS H a b).mkQ (diag a b g t) := by sorry
end OMA.S_mo_190833
