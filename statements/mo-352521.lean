import Mathlib

/-!
# A graph on at least two vertices with an isolated vertex is not connected

Title of the post: 'When is a large graph with a given degree sequence likely to be connected?'.

Source: https://mathoverflow.net/questions/352521

The posing sentences, quoted from the post (TeX as posted):

'Suppose we have $n$ vertices. Of these, precisely $n_d = f_d n$ have degree $d$ : thus we have a degree sequence
$$( \overbrace{0,\dots,0}^{\text{$n_0$ times}},\; \overbrace{1,\dots,1}^{\text{$n_1$ times}},\;
\overbrace{2,\dots,2}^{\text{$n_2$ times}}, \dots). $$'

'Clearly, if the $f_0 \ne 0$ , then there are isolated vertices and the graph is not connected. Therefore, one
condition is that $f_0 = 0$ .'

Reading choices.
* The graph is a simple graph G on a finite vertex set V with n = Fintype.card V ≥ 2 vertices (the post is about
  large n; for n = 1 the single vertex has degree 0 and the graph is connected).
* 'f_0 ≠ 0' means n_0 = f_0 n ≥ 1, i.e. some vertex has degree 0, which is what 'there are isolated vertices'
  says. The claim stated: then G is not connected (whatever the rest of the degree sequence is), so f_0 = 0 is
  necessary for connectivity.
* The post's question (a threshold on the degree distribution above which a uniformly random graph with that
  degree sequence is connected with probability tending to 1) is not formalized.

When this statement was written the page had four answers, not used here.
-/

namespace OMA.S_mo_352521

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ Fintype.card V → (∃ v, G.degree v = 0) → ¬ G.Connected := by
  sorry

end OMA.S_mo_352521
