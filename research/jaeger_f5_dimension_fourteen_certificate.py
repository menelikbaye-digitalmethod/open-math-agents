"""The nowhere-zero point theorem through dimension fourteen over F5

Credit: @menelikbaye-digitalmethod

This file gives a mathematical argument and a standard-library Python checker
for its finite arithmetic step. The dimension-13 theorem and the earlier
contractions used below have Lean proofs at
https://github.com/menelikbaye-digitalmethod/open-math-agents/blob/11622d53cf1a8a914b1f2bbc79cb6e221feabac0/research/jaeger_f5_through_dimension_thirteen.lean
The new dimension-14 deductions are presented here as a written proof.

Write V=F5^14. The fourteen input coordinates and fourteen output coordinates
of an invertible matrix are two bases of V*. Regard their union as a labelled
family. Its evaluation code C is the graph of the matrix. Its orthogonal D
is the relation code. Suppose there is no x where all 28 coordinates are
nonzero. The lower-dimensional theorem and the contractions six_direction,
dual_min_five and dual_plane_support in the linked file imply that C and D
have respective minimum weights at least 7 and 5, and every plane of D has
support at least 7. We prove every plane in C must use at least 10 labels,
then contradict this by an integer certificate.

1. Sparse subsets in a least counterexample.

For any subset T of the labels of rank r (dimension of its span), |T|<=2r:
each of the two bases contributes at most r labels. In fact |T|<=2r-2 if
2<=r<14. To prove this, suppose there are at least 2r-1. Retain r labels
from one basis and r-1 from the other; these have rank r. Interchange the
bases if needed. The r input labels give a coordinate block x of dimension
r, leaving variables y of dimension m=14-r. The selected r-1 outputs depend
only on x and are independent. The other m+1 outputs are Bx+Ey. The map E
is injective by invertibility of the whole matrix. Choose a nonzero linear
functional lambda on the m+1 outputs killing the image of E. The form
lambda B on x and the selected r-1 output forms are independent: a relation
would be a dependence in the original output basis, and lambda is nonzero.
The result in dimension r gives an x with all its r inputs, the r-1 outputs,
and lambda Bx nonzero. For this fixed x, (t,y) -> t Bx + Ey is invertible:
apply lambda, then use injectivity of E. The result in dimension m+1 gives
nonzero t, all y coordinates nonzero and all m+1 outputs nonzero. Replace
y by y/t. All original coordinates are now nonzero, a contradiction.
Both r and m+1 are strictly less than 14. Rank-one subsets have at most
one label because D has minimum weight at least 5.

In particular a k-dimensional shortening of D, for 0<k<14, has support
at least 2k+1. Indeed on a label set S its dimension is k=|S|-rank(S);
equality |S|=2k would saturate rank k in a proper positive rank. The same
bound holds for C by complementarity: dim C on S equals 14-|S^c| plus
dim D on S^c. In the equality case |S|=2k, the complementary shortening
of D would have dimension 14-k and use 2(14-k) labels. The ordinary bound
|S|>=2k follows for each code also by injectivity of both projections.

2. Avoiding two independent families.

If a labelled family of forms on a space W has |T|<=2 rank(T) for every
subset T, it splits into two independent families. Here is a proof. For
each form f give its label two possible representatives (f,0) and (0,f)
in W* direct sum W*. The candidates of any T together span dimension
2 rank(T). More generally, candidates admit independent representatives if
their span on every subset has dimension at least its size. Induct on the
number of labels. If a proper nonempty subset attains equality, first choose
representatives in that subset. They span all its candidates. Quotient by
that span and apply induction to the remaining labels; the dimension
condition follows by adjoining the equality subset. If all nonempty proper
subsets have slack, choose a nonzero representative of one label and quotient
by its line. Each remaining subset loses at most one dimension. The empty
and singleton base cases follow directly. Lift the chosen representatives.
The summands of the direct sum give the desired partition of the forms.
Extend each independent family to a basis. When dim W<14 the theorem in
that dimension gives a point where every form in both families is nonzero.

3. Contracting a quinary plane on nine coordinates.

A plane U of C has at least nine active labels: each active label is nonzero
on 20 vectors of the plane and the 24 nonzero vectors have weight >=7.
Identify U with its preimage in V. If U has exactly nine active labels,
the restricted linear forms, called gradients below, have at most two in
each projective direction. Indeed a nonzero plane vector kills them all
in any one direction and has weight at least seven. There are six directions
in the projective line over F5. Thus the multiplicities of nonempty
directions are either (2,2,2,1,1,1) or (2,2,2,2,1). All other labels are
static forms vanishing on U.

Six directions. For x in V let Q(x) be the sum over u in U of the product
of the nine active coordinates at x+u. In two coordinates on U, a monomial
has nonzero sum only when each exponent is a positive multiple of four.
Of the homogeneous degrees 0 through 9 only degree 8 can contribute; thus
Q is linear in x. The coefficient of an active label is the sum over U of
the product of the other eight gradients. Deleting a label in a double
direction leaves every direction, so the product vanishes everywhere.
Deleting a singleton leaves five directions. Their kernels leave exactly
four nonzero vectors on the missing line; the degree-eight product there
is nonzero and constant under nonzero scalar multiplication. Its sum is
nonzero in F5. Hence Q is a combination of exactly three original labels
with nonzero coefficients, and D has no such relation. Thus Q is nonzero.
It vanishes on U by translation invariance.

On V/U consider the static labels together with Q. Any nonempty subset T
of static labels has |T|<=2 rank(T)-1 by step 1, since its rank is at most
12; adjoining Q preserves the two-family inequality whether or not the
rank increases. The singleton Q is nonzero. Step 2 gives x where the
statics and Q are nonzero. Some u in U then makes all active coordinates
nonzero as well.

Five directions. Choose two labels in one double direction and normalize
their gradients to coincide by rescaling. Their difference d vanishes on U
and is nonzero, by the minimum weight of D. Restrict x to ker d. These two
coordinates are now equal throughout x+U, so one may be discarded. The
remaining eight gradients represent exactly five directions. For every
such x the sum over U of the eight factors is nonzero: only the homogeneous
degree-eight part contributes, and the four vectors on the missing line
give the same nonzero summand as above. It suffices to avoid the static
forms on W=(ker d)/U. Restricting a subset of static forms of rank r to
ker d loses at most one rank, and passing to W preserves that new rank.
For r>=2 step 1 gives |T|<=2r-2. For r=1 there is just one label; it
cannot be proportional to d by the absence of a relation on three original
labels. Step 2 in dimension 11 supplies x. The nonzero sum supplies u.
This excludes both possible planes with nine active labels.

4. The finite certificate.

For k>=2 a k-dimensional subcode uses at least d2+k-2 positions when each
plane uses at least d2 positions. Taking the kernel of an active coordinate
decreases its dimension by one and removes at least one position. Combine
this with step 1 and the two minimum weights in minimum_support below.
For a t-subset S of the 28 labels, let k be the dimension of D on S;
C on the complement has dimension 14+k-t by orthogonality. P(t,k) counts
these subsets, U(t,k) counts single-label extensions from that class on
which k increases. Mass rows count subsets. Moment rows count pairs of a
word and a subset containing its support, in D or in the complementary C.
Flow rows count edges between successive sizes. An incoming dimension-
increasing edge ends at an active label in the D shortening, with every
such marked label giving one edge. An outgoing dimension-preserving edge
deletes an active label from the complementary C shortening, with every
such marked label giving one edge. These facts give the two support
inequalities. The remaining inequality bounds the number of outgoing edges.
The checker adds signed multiples of the equalities and nonnegative multiples
of the inequalities, subtracts the desired objective, and compensates any
positive residual coefficient with an upper bound on that variable. The
result is a strictly positive lower bound for the number of words of C of
weight 28 under the counterexample hypotheses. This contradiction completes
the argument.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb


def minimum_support(dual, rank):
    if rank == 0:
        return 0
    if rank == 1:
        return 5 if dual else 7
    return max(rank + (5 if dual else 8), 2*rank + int(rank < 14))


def upper(key):
    kind, *indices = key
    if kind in ("D", "C"):
        return 5**14 if 0 <= indices[0] <= 28 else 0
    t, k = indices
    grade = 14 + k - t
    if not (0 <= t <= 28 and 0 <= k <= min(t,14) and 0 <= grade <= 14):
        return 0
    if minimum_support(True,k) > t or minimum_support(False,grade) > 28-t:
        return 0
    return comb(28,t) * (28-t if kind == "U" else 1)


def verify(rows, denominator):
    if denominator <= 0:
        raise ValueError("The objective multiplier must be positive")
    coefficients = defaultdict(int)
    total = 0
    for multiplier, (rule, *args) in rows:
        def add(key, value):
            coefficients[key] += multiplier * value
        if rule == "mass":
            t, = args
            for k in range(15):
                add(("P",t,k),1)
            total += multiplier * comb(28,t)
        elif rule == "moment":
            side,t = args
            dual = side == "V"
            size = t if dual else 28-t
            for k in range(15):
                dimension = k if dual else 14+k-t
                if dimension >= 0:
                    add(("P",t,k),5**dimension)
            for w in range(size+1):
                add(("D" if dual else "C",w),-comb(28-w,size-w))
        elif rule == "flow":
            t,k = args
            add(("P",t+1,k),t+1)
            add(("P",t,k),-(28-t))
            add(("U",t,k),1)
            add(("U",t,k-1),-1)
        else:
            if multiplier < 0:
                raise ValueError("Negative multiplier on an inequality")
            t,k = args
            if rule == "dualActive":
                add(("U",t-1,k-1),1)
                add(("P",t,k),-minimum_support(True,k))
            elif rule == "graphActive":
                add(("P",t,k),28-t-minimum_support(False,14+k-t))
                add(("U",t,k),-1)
            elif rule == "out":
                add(("P",t,k),28-t)
                add(("U",t,k),-1)
            else:
                raise ValueError(rule)
    add_objective = ("C",28)
    coefficients[add_objective] -= denominator
    residual = sum(max(0,coefficient)*upper(key) for key,coefficient in coefficients.items())
    return Fraction(total-residual,denominator)


CERTIFICATE = [
    [10916161332348220825195312500, ["mass", 0]],
    [-72124426180275207519531250000, ["moment", "V", 0]],
    [-1000000000000000000, ["moment", "W", 0]],
    [-2403992159747392381940569196, ["flow", 0, 0]],
    [1000000000000000112, ["moment", "W", 1]],
    [-43825519805458977108909970, ["flow", 1, 0]],
    [-43825519805458977108909970, ["flow", 1, 1]],
    [-1000000000000000496, ["moment", "W", 2]],
    [-12761217869650695204589248, ["flow", 2, 0]],
    [-12761217869650695204589248, ["flow", 2, 1]],
    [1000000000000001145, ["moment", "W", 3]],
    [421778855641918811169299, ["flow", 3, 0]],
    [421778855641918811169299, ["flow", 3, 1]],
    [8078509577432344131562882, ["moment", "V", 4]],
    [-1000000000000001984, ["moment", "W", 4]],
    [-133079697024254804711348, ["mass", 5]],
    [-1820045302975751529828678, ["moment", "V", 5]],
    [1000000000000003307, ["moment", "W", 5]],
    [23144295134653009515017, ["flow", 5, 1]],
    [23144295134653009515017, ["flow", 5, 2]],
    [384838926216338092293425, ["moment", "V", 6]],
    [-1000000000000003484, ["moment", "W", 6]],
    [-263003353802875108125, ["flow", 6, 0]],
    [-263003353802875108125, ["flow", 6, 1]],
    [-263003353802875108125, ["flow", 6, 2]],
    [1841023476620099982766, ["mass", 7]],
    [-78124999999999373173626, ["moment", "V", 7]],
    [999999999999992188, ["moment", "W", 7]],
    [2353575770557197605, ["flow", 7, 2]],
    [-22358969819840235201, ["flow", 7, 3]],
    [15624999999999175542654, ["moment", "V", 8]],
    [-999999999999947235, ["moment", "W", 8]],
    [1390166544604447602, ["flow", 8, 2]],
    [-7093085162585895008, ["flow", 8, 3]],
    [-44103140469551759928, ["flow", 8, 4]],
    [-666180995525333652, ["mass", 9]],
    [-3124333819004024055654, ["moment", "V", 9]],
    [999999999999855796, ["moment", "W", 9]],
    [140248630636912348, ["flow", 9, 1]],
    [987825104306649622, ["flow", 9, 2]],
    [987825104306649622, ["flow", 9, 3]],
    [987825104306649622, ["flow", 9, 4]],
    [987825104306649622, ["flow", 9, 5]],
    [-72671, ["mass", 10]],
    [624971511796721585051, ["moment", "V", 10]],
    [-999954418874754346, ["moment", "W", 10]],
    [38957952954726135, ["flow", 10, 1]],
    [219178651521231393, ["flow", 10, 2]],
    [548791724618422765, ["flow", 10, 3]],
    [548791724618422765, ["flow", 10, 4]],
    [548791724618422765, ["flow", 10, 5]],
    [5273809169510539, ["mass", 11]],
    [-124942599762266286186, ["moment", "V", 11]],
    [999498607624774031, ["moment", "W", 11]],
    [12508969473542695, ["flow", 11, 1]],
    [60167579805842565, ["flow", 11, 2]],
    [161520708763953933, ["flow", 11, 3]],
    [161520708763953933, ["flow", 11, 4]],
    [161520708763953933, ["flow", 11, 5]],
    [161520708763953933, ["flow", 11, 6]],
    [-15841299981363363, ["mass", 12]],
    [24940632443741467866, ["moment", "V", 12]],
    [-996991645750404193, ["moment", "W", 12]],
    [9432999140015722, ["flow", 12, 1]],
    [48036992806034481, ["flow", 12, 2]],
    [193234041949448319, ["flow", 12, 3]],
    [738951230846343518, ["flow", 12, 4]],
    [3214154352934545670, ["flow", 12, 5]],
    [3214154352934545670, ["flow", 12, 6]],
    [-288033957908386495, ["mass", 13]],
    [-4929531736748547627, ["moment", "V", 13]],
    [987130772436400237, ["moment", "W", 13]],
    [19355782763749866, ["flow", 13, 1]],
    [14618141916277050, ["flow", 13, 2]],
    [121846524897914380, ["flow", 13, 3]],
    [548880382595401280, ["flow", 13, 4]],
    [2226692017787604090, ["flow", 13, 5]],
    [9143612168529888504, ["flow", 13, 6]],
    [9143612168529888504, ["flow", 13, 7]],
    [30466969832816793, ["mass", 14]],
    [953768569228882768, ["moment", "V", 14]],
    [-956710932449621852, ["moment", "W", 14]],
    [1966043329434151, ["flow", 14, 0]],
    [1966043329434151, ["flow", 14, 1]],
    [36478275139922740, ["flow", 14, 3]],
    [145179328137792796, ["flow", 14, 4]],
    [253810154781090644, ["flow", 14, 5]],
    [253810154781090644, ["flow", 14, 6]],
    [253810154781090644, ["flow", 14, 7]],
    [-36863312426890935, ["mass", 15]],
    [-174655901676766088, ["moment", "V", 15]],
    [880652170869208563, ["moment", "W", 15]],
    [160315380256263715, ["flow", 15, 4]],
    [552558766890344444, ["flow", 15, 5]],
    [2062296867391978242, ["flow", 15, 6]],
    [2062296867391978242, ["flow", 15, 7]],
    [29088455709690425, ["moment", "V", 16]],
    [-727211392742260615, ["moment", "W", 16]],
    [377188584772551903, ["flow", 16, 5]],
    [1114179547645867708, ["flow", 16, 6]],
    [-87, ["mass", 17]],
    [-3913346587484797, ["moment", "V", 17]],
    [489168323435599674, ["moment", "W", 17]],
    [850924526602423349, ["flow", 17, 6]],
    [850924526602423349, ["flow", 17, 7]],
    [17830076675461124, ["mass", 18]],
    [355758780680436, ["moment", "V", 18]],
    [-240179314600733622, ["moment", "W", 18]],
    [-23773435567281477, ["flow", 18, 6]],
    [112923818944587010, ["moment", "W", 19]],
    [12547090993843002, ["flow", 19, 5]],
    [12547090993843002, ["flow", 19, 6]],
    [12547090993843002, ["flow", 19, 7]],
    [-250941819876860037, ["mass", 20]],
    [-8457339427816064440, ["moment", "W", 22]],
    [-1409556571302677407, ["flow", 22, 8]],
    [-1409556571302677407, ["flow", 22, 9]],
    [-34535753032401419977, ["mass", 23]],
    [66955554172363000329, ["moment", "W", 23]],
    [-222111973861768132164, ["moment", "W", 24]],
    [-55527993465442033041, ["flow", 24, 11]],
    [1388199836636050826027, ["mass", 25]],
    [-3500572009366808863229, ["mass", 26]],
    [3500572009366808863229, ["moment", "W", 26]],
    [-15373990531180320041520, ["moment", "W", 27]],
    [-15373990531180320041520, ["flow", 27, 13]],
    [-15373990531180320041520, ["flow", 27, 14]],
    [430471734873048961162567, ["mass", 28]],
    [23144295134653009515017, ["dualActive", 6, 1]],
    [24712545590454144479, ["graphActive", 7, 2]],
    [2353575770557197605, ["dualActive", 8, 2]],
    [8483251707190343089, ["graphActive", 8, 2]],
    [37010055307003973784, ["graphActive", 8, 3]],
    [1390166544604447602, ["dualActive", 9, 2]],
    [140248630636912348, ["dualActive", 10, 1]],
    [847576473669737274, ["dualActive", 10, 2]],
    [38957952954726135, ["dualActive", 11, 1]],
    [180220698566505258, ["dualActive", 11, 2]],
    [329613073097191371, ["dualActive", 11, 3]],
    [12508969473542695, ["dualActive", 12, 1]],
    [47658610332299868, ["dualActive", 12, 2]],
    [101353128958215863, ["dualActive", 12, 3]],
    [35238979059366637, ["graphActive", 13, 0]],
    [9432999140015722, ["dualActive", 13, 1]],
    [94459215815462077, ["graphActive", 13, 1]],
    [38603993666018760, ["dualActive", 13, 2]],
    [145197049143413837, ["dualActive", 13, 3]],
    [545717188896895169, ["dualActive", 13, 4]],
    [2475203122088202152, ["dualActive", 13, 5]],
    [54594761823116503, ["dualActive", 14, 1]],
    [1966043329434151, ["graphActive", 14, 1]],
    [89721574967989254, ["dualActive", 14, 2]],
    [116622287158425967, ["graphActive", 14, 2]],
    [107228382981637330, ["dualActive", 14, 3]],
    [427033857697486900, ["dualActive", 14, 4]],
    [1677811635192202810, ["dualActive", 14, 5]],
    [6916920150742284413, ["dualActive", 14, 6]],
    [153100562298348700, ["dualActive", 15, 3]],
    [176725707193462028, ["graphActive", 15, 3]],
    [108701052997870062, ["dualActive", 15, 4]],
    [108630826643297848, ["dualActive", 15, 5]],
    [337041087449725743, ["dualActive", 16, 4]],
    [234161851473657267, ["graphActive", 16, 4]],
    [392243386634080729, ["dualActive", 16, 5]],
    [1509738100501633798, ["dualActive", 16, 6]],
    [1114179547645867708, ["graphActive", 16, 6]],
    [611350436246209170, ["dualActive", 17, 5]],
    [312648857574912780, ["graphActive", 17, 5]],
    [736990962873315805, ["dualActive", 17, 6]],
    [23773435567281477, ["graphActive", 18, 5]],
    [1163573384177336255, ["dualActive", 18, 6]],
    [55527993465442033041, ["out", 24, 10]],
]
DENOMINATOR = 1000000000000000000

if __name__ == "__main__":
    bound = verify(CERTIFICATE,DENOMINATOR)
    if bound <= 0:
        raise SystemExit("The certificate did not establish a positive bound")
    print(f"Verified {len(CERTIFICATE)} rows. Exact lower bound: {bound}.")
