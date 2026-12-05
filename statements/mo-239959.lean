import Mathlib

/-!
In dimension one, with c = 2 and ε = 1, the unimodular matrices are 1 and
-1 and C₁ = {0,1}. Over the four equally likely ordered pairs of matrices,
the total number of collisions between their transformed copies of C₁ is 6;
the expected number is therefore 3/2.

Source: https://mathoverflow.net/questions/239959
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239959

def units : Finset ℤ := {-1, 1}
def cube : Finset ℤ := {0, 1}
def imageCube (m : ℤ) : Finset ℤ := cube.image (fun x => m * x)

theorem main :
    (units.product units).card = 4 ∧
    (∑ p ∈ units.product units, ((imageCube p.1) ∩ (imageCube p.2)).card) = 6 ∧
    (6 : ℚ) / 4 = 3 / 2 := by sorry

end OMA.S_mo_239959