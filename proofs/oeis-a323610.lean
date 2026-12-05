import OMAStatements.S_oeis_a323610

/-!
OEIS A323610: DISPROOF of the earlier conjecture that the 5-powerful numbers begin with 64.
As the entry records, D. Boyd's set
`A = {1,2,7,10,11,12,13,14,16,17,21,22,27,28,32,33,35,36,37,38,39,42,47,48}` splits `{1, ..., 48}`
with equal sums of `j`-th powers for `j = 0, ..., 5` (24, 588, 19012, 691488, 26825932,
1084022688 on both sides), so 48 < 64 is 5-powerful. The sums are checked by `decide`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323610.main) := fun h =>
  h.2 48 (by decide) (by decide) ⟨{1, 2, 7, 10, 11, 12, 13, 14, 16, 17, 21, 22, 27, 28, 32, 33, 35, 36, 37, 38, 39, 42,
    47, 48}, by decide, by decide +kernel⟩
