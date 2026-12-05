import OMAStatements.S_oeis_a008544
-- Credit: @uchiha-asha
/-!
# A008544: Mathar's recurrence for the triple factorials

From the product, a(n) = (3n − 1)·a(n−1) and a(n−2) = (3n − 7)·a(n−3), so the four-term expression
splits into two vanishing pairs (Bill McEachen's argument in the entry). The proof peels the last
factors off the products and compares.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a008544.main := by
  rintro (_|_|_|m) h <;> simp_all [S_oeis_a008544.a, Finset.prod_range_succ]
  ring
