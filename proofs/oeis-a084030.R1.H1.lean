import OMAReductions.R_oeis_a084030_R1
-- Adapted from upstream root proof on lefttosolve2/open-math-agents:main.

/-!
# OEIS A084030

The large-row argument and its auxiliary lemmas are adapted from the work of
DemosMathNT, INTEGRAL and the author of open-math-agents PR #30086, and from
the accepted reductions for A084030. The small rows use newly generated
compact certificates. Each code stores one leading digit and a short suffix,
with implicit zero padding. The kernel checks the short digit sum, divisibility
of the padded value, and strictly increasing codes for distinctness.
-/
/-! ## CornerTable (verbatim, imports stripped) -/

/-- Temoins du coin residuel de `residue_reach` : pour
    m in {11,19,23}, L in {7,8,9}, tout residu t mod m, et
    r0 <= 4 implique dans la somme des chiffres, une entree
    (m, L, t, code) avec code = somme u_e 10^e verifiant
    u_e <= 8, somme u_e = 4L + r0, fibre = t (mod m).
    Certificat fini verifie par decide (kernel). -/
def witCorner : List (ℕ × ℕ × ℕ × ℕ) := [
    (11, 7, 0, 8881300),
    (11, 7, 1, 8866000),
    (11, 7, 2, 8880400),
    (11, 7, 3, 8875000),
    (11, 7, 4, 8780500),
    (11, 7, 5, 8884000),
    (11, 7, 6, 8680600),
    (11, 7, 7, 8883100),
    (11, 7, 8, 8848000),
    (11, 7, 9, 8882200),
    (11, 7, 10, 8857000),
    (11, 7, 0, 8867000),
    (11, 7, 1, 8881400),
    (11, 7, 2, 8876000),
    (11, 7, 3, 8880500),
    (11, 7, 4, 8885000),
    (11, 7, 5, 8780600),
    (11, 7, 6, 8884100),
    (11, 7, 7, 8680700),
    (11, 7, 8, 8883200),
    (11, 7, 9, 8858000),
    (11, 7, 10, 8882300),
    (11, 7, 0, 8882400),
    (11, 7, 1, 8877000),
    (11, 7, 2, 8881500),
    (11, 7, 3, 8886000),
    (11, 7, 4, 8880600),
    (11, 7, 5, 8885100),
    (11, 7, 6, 8780700),
    (11, 7, 7, 8884200),
    (11, 7, 8, 8680800),
    (11, 7, 9, 8883300),
    (11, 7, 10, 8868000),
    (11, 7, 0, 8878000),
    (11, 7, 1, 8882500),
    (11, 7, 2, 8887000),
    (11, 7, 3, 8881600),
    (11, 7, 4, 8886100),
    (11, 7, 5, 8880700),
    (11, 7, 6, 8885200),
    (11, 7, 7, 8780800),
    (11, 7, 8, 8884300),
    (11, 7, 9, 8868010),
    (11, 7, 10, 8883400),
    (11, 7, 0, 8883500),
    (11, 7, 1, 8888000),
    (11, 7, 2, 8882600),
    (11, 7, 3, 8887100),
    (11, 7, 4, 8881700),
    (11, 7, 5, 8886200),
    (11, 7, 6, 8880800),
    (11, 7, 7, 8885300),
    (11, 7, 8, 8868020),
    (11, 7, 9, 8884400),
    (11, 7, 10, 8878010),
    (11, 8, 0, 88880000),
    (11, 8, 1, 88835000),
    (11, 8, 2, 88780100),
    (11, 8, 3, 88844000),
    (11, 8, 4, 88680200),
    (11, 8, 5, 88853000),
    (11, 8, 6, 88808000),
    (11, 8, 7, 88862000),
    (11, 8, 8, 88817000),
    (11, 8, 9, 88871000),
    (11, 8, 10, 88826000),
    (11, 8, 0, 88836000),
    (11, 8, 1, 88880100),
    (11, 8, 2, 88845000),
    (11, 8, 3, 88780200),
    (11, 8, 4, 88854000),
    (11, 8, 5, 88680300),
    (11, 8, 6, 88863000),
    (11, 8, 7, 88818000),
    (11, 8, 8, 88872000),
    (11, 8, 9, 88827000),
    (11, 8, 10, 88881000),
    (11, 8, 0, 88881100),
    (11, 8, 1, 88846000),
    (11, 8, 2, 88880200),
    (11, 8, 3, 88855000),
    (11, 8, 4, 88780300),
    (11, 8, 5, 88864000),
    (11, 8, 6, 88680400),
    (11, 8, 7, 88873000),
    (11, 8, 8, 88828000),
    (11, 8, 9, 88882000),
    (11, 8, 10, 88837000),
    (11, 8, 0, 88847000),
    (11, 8, 1, 88881200),
    (11, 8, 2, 88856000),
    (11, 8, 3, 88880300),
    (11, 8, 4, 88865000),
    (11, 8, 5, 88780400),
    (11, 8, 6, 88874000),
    (11, 8, 7, 88680500),
    (11, 8, 8, 88883000),
    (11, 8, 9, 88838000),
    (11, 8, 10, 88882100),
    (11, 8, 0, 88882200),
    (11, 8, 1, 88857000),
    (11, 8, 2, 88881300),
    (11, 8, 3, 88866000),
    (11, 8, 4, 88880400),
    (11, 8, 5, 88875000),
    (11, 8, 6, 88780500),
    (11, 8, 7, 88884000),
    (11, 8, 8, 88680600),
    (11, 8, 9, 88883100),
    (11, 8, 10, 88848000),
    (11, 9, 0, 888570000),
    (11, 9, 1, 888822000),
    (11, 9, 2, 888480000),
    (11, 9, 3, 888831000),
    (11, 9, 4, 886806000),
    (11, 9, 5, 888840000),
    (11, 9, 6, 887805000),
    (11, 9, 7, 888750000),
    (11, 9, 8, 888804000),
    (11, 9, 9, 888660000),
    (11, 9, 10, 888813000),
    (11, 9, 0, 888823000),
    (11, 9, 1, 888580000),
    (11, 9, 2, 888832000),
    (11, 9, 3, 886807000),
    (11, 9, 4, 888841000),
    (11, 9, 5, 887806000),
    (11, 9, 6, 888850000),
    (11, 9, 7, 888805000),
    (11, 9, 8, 888760000),
    (11, 9, 9, 888814000),
    (11, 9, 10, 888670000),
    (11, 9, 0, 888680000),
    (11, 9, 1, 888833000),
    (11, 9, 2, 886808000),
    (11, 9, 3, 888842000),
    (11, 9, 4, 887807000),
    (11, 9, 5, 888851000),
    (11, 9, 6, 888806000),
    (11, 9, 7, 888860000),
    (11, 9, 8, 888815000),
    (11, 9, 9, 888770000),
    (11, 9, 10, 888824000),
    (11, 9, 0, 888834000),
    (11, 9, 1, 888680100),
    (11, 9, 2, 888843000),
    (11, 9, 3, 887808000),
    (11, 9, 4, 888852000),
    (11, 9, 5, 888807000),
    (11, 9, 6, 888861000),
    (11, 9, 7, 888816000),
    (11, 9, 8, 888870000),
    (11, 9, 9, 888825000),
    (11, 9, 10, 888780000),
    (11, 9, 0, 888780100),
    (11, 9, 1, 888844000),
    (11, 9, 2, 888680200),
    (11, 9, 3, 888853000),
    (11, 9, 4, 888808000),
    (11, 9, 5, 888862000),
    (11, 9, 6, 888817000),
    (11, 9, 7, 888871000),
    (11, 9, 8, 888826000),
    (11, 9, 9, 888880000),
    (11, 9, 10, 888835000),
    (19, 7, 0, 7786000),
    (19, 7, 1, 6787000),
    (19, 7, 2, 8866000),
    (19, 7, 3, 7867000),
    (19, 7, 4, 6868000),
    (19, 7, 5, 8776000),
    (19, 7, 6, 7777000),
    (19, 7, 7, 6778000),
    (19, 7, 8, 8686000),
    (19, 7, 9, 8884000),
    (19, 7, 10, 7885000),
    (19, 7, 11, 6886000),
    (19, 7, 12, 5887000),
    (19, 7, 13, 4888000),
    (19, 7, 14, 8677000),
    (19, 7, 15, 8875000),
    (19, 7, 16, 7876000),
    (19, 7, 17, 6877000),
    (19, 7, 18, 8785000),
    (19, 7, 0, 8677100),
    (19, 7, 1, 8687000),
    (19, 7, 2, 8885000),
    (19, 7, 3, 7886000),
    (19, 7, 4, 6887000),
    (19, 7, 5, 5888000),
    (19, 7, 6, 6787100),
    (19, 7, 7, 8678000),
    (19, 7, 8, 8876000),
    (19, 7, 9, 7877000),
    (19, 7, 10, 6878000),
    (19, 7, 11, 8786000),
    (19, 7, 12, 7787000),
    (19, 7, 13, 6788000),
    (19, 7, 14, 8867000),
    (19, 7, 15, 7868000),
    (19, 7, 16, 6886100),
    (19, 7, 17, 8777000),
    (19, 7, 18, 7778000),
    (19, 7, 0, 8867100),
    (19, 7, 1, 8877000),
    (19, 7, 2, 7878000),
    (19, 7, 3, 8777100),
    (19, 7, 4, 8787000),
    (19, 7, 5, 7788000),
    (19, 7, 6, 8687100),
    (19, 7, 7, 8868000),
    (19, 7, 8, 7886100),
    (19, 7, 9, 6887100),
    (19, 7, 10, 8778000),
    (19, 7, 11, 6787200),
    (19, 7, 12, 8678100),
    (19, 7, 13, 8688000),
    (19, 7, 14, 8886000),
    (19, 7, 15, 7887000),
    (19, 7, 16, 6888000),
    (19, 7, 17, 7787100),
    (19, 7, 18, 6788100),
    (19, 7, 0, 8886100),
    (19, 7, 1, 7887100),
    (19, 7, 2, 6888100),
    (19, 7, 3, 7787200),
    (19, 7, 4, 6788200),
    (19, 7, 5, 8867200),
    (19, 7, 6, 8877100),
    (19, 7, 7, 8887000),
    (19, 7, 8, 7888000),
    (19, 7, 9, 8787100),
    (19, 7, 10, 7788100),
    (19, 7, 11, 8687200),
    (19, 7, 12, 8868100),
    (19, 7, 13, 8878000),
    (19, 7, 14, 6887200),
    (19, 7, 15, 8778100),
    (19, 7, 16, 8788000),
    (19, 7, 17, 8678200),
    (19, 7, 18, 8688100),
    (19, 7, 0, 8888000),
    (19, 7, 1, 8778200),
    (19, 7, 2, 8788100),
    (19, 7, 3, 8678300),
    (19, 7, 4, 8688200),
    (19, 7, 5, 8886200),
    (19, 7, 6, 7887200),
    (19, 7, 7, 6888200),
    (19, 7, 8, 7787300),
    (19, 7, 9, 6788300),
    (19, 7, 10, 8867300),
    (19, 7, 11, 8877200),
    (19, 7, 12, 8887100),
    (19, 7, 13, 7888100),
    (19, 7, 14, 8787200),
    (19, 7, 15, 7788200),
    (19, 7, 16, 8687300),
    (19, 7, 17, 8868200),
    (19, 7, 18, 8878100),
    (19, 8, 0, 88682000),
    (19, 8, 1, 88880000),
    (19, 8, 2, 87881000),
    (19, 8, 3, 86882000),
    (19, 8, 4, 78872000),
    (19, 8, 5, 77873000),
    (19, 8, 6, 88673000),
    (19, 8, 7, 88871000),
    (19, 8, 8, 87872000),
    (19, 8, 9, 86873000),
    (19, 8, 10, 88781000),
    (19, 8, 11, 87782000),
    (19, 8, 12, 86783000),
    (19, 8, 13, 88862000),
    (19, 8, 14, 68882000),
    (19, 8, 15, 67883000),
    (19, 8, 16, 88772000),
    (19, 8, 17, 78881000),
    (19, 8, 18, 77882000),
    (19, 8, 0, 88872000),
    (19, 8, 1, 87873000),
    (19, 8, 2, 86874000),
    (19, 8, 3, 88782000),
    (19, 8, 4, 87783000),
    (19, 8, 5, 86784000),
    (19, 8, 6, 88863000),
    (19, 8, 7, 68883000),
    (19, 8, 8, 67884000),
    (19, 8, 9, 88773000),
    (19, 8, 10, 78882000),
    (19, 8, 11, 77883000),
    (19, 8, 12, 88683000),
    (19, 8, 13, 88881000),
    (19, 8, 14, 87882000),
    (19, 8, 15, 86883000),
    (19, 8, 16, 78873000),
    (19, 8, 17, 77874000),
    (19, 8, 18, 88674000),
    (19, 8, 0, 68884000),
    (19, 8, 1, 67885000),
    (19, 8, 2, 88774000),
    (19, 8, 3, 78883000),
    (19, 8, 4, 77884000),
    (19, 8, 5, 88684000),
    (19, 8, 6, 88882000),
    (19, 8, 7, 87883000),
    (19, 8, 8, 86884000),
    (19, 8, 9, 78874000),
    (19, 8, 10, 77875000),
    (19, 8, 11, 88675000),
    (19, 8, 12, 88873000),
    (19, 8, 13, 87874000),
    (19, 8, 14, 86875000),
    (19, 8, 15, 88783000),
    (19, 8, 16, 87784000),
    (19, 8, 17, 86785000),
    (19, 8, 18, 88864000),
    (19, 8, 0, 87884000),
    (19, 8, 1, 86885000),
    (19, 8, 2, 78875000),
    (19, 8, 3, 77876000),
    (19, 8, 4, 88676000),
    (19, 8, 5, 88874000),
    (19, 8, 6, 87875000),
    (19, 8, 7, 86876000),
    (19, 8, 8, 88784000),
    (19, 8, 9, 87785000),
    (19, 8, 10, 86786000),
    (19, 8, 11, 88865000),
    (19, 8, 12, 68885000),
    (19, 8, 13, 67886000),
    (19, 8, 14, 88775000),
    (19, 8, 15, 78884000),
    (19, 8, 16, 77885000),
    (19, 8, 17, 88685000),
    (19, 8, 18, 88883000),
    (19, 8, 0, 86877000),
    (19, 8, 1, 88785000),
    (19, 8, 2, 87786000),
    (19, 8, 3, 86787000),
    (19, 8, 4, 88866000),
    (19, 8, 5, 68886000),
    (19, 8, 6, 67887000),
    (19, 8, 7, 88776000),
    (19, 8, 8, 78885000),
    (19, 8, 9, 77886000),
    (19, 8, 10, 88686000),
    (19, 8, 11, 88884000),
    (19, 8, 12, 87885000),
    (19, 8, 13, 86886000),
    (19, 8, 14, 78876000),
    (19, 8, 15, 77877000),
    (19, 8, 16, 88677000),
    (19, 8, 17, 88875000),
    (19, 8, 18, 87876000),
    (19, 9, 0, 888750000),
    (19, 9, 1, 868770000),
    (19, 9, 2, 877860000),
    (19, 9, 3, 888660000),
    (19, 9, 4, 678870000),
    (19, 9, 5, 788850000),
    (19, 9, 6, 886860000),
    (19, 9, 7, 878850000),
    (19, 9, 8, 788760000),
    (19, 9, 9, 886770000),
    (19, 9, 10, 878760000),
    (19, 9, 11, 887850000),
    (19, 9, 12, 867870000),
    (19, 9, 13, 688860000),
    (19, 9, 14, 887760000),
    (19, 9, 15, 778860000),
    (19, 9, 16, 888840000),
    (19, 9, 17, 868860000),
    (19, 9, 18, 778770000),
    (19, 9, 0, 688870000),
    (19, 9, 1, 887770000),
    (19, 9, 2, 778870000),
    (19, 9, 3, 888850000),
    (19, 9, 4, 868870000),
    (19, 9, 5, 778780000),
    (19, 9, 6, 888760000),
    (19, 9, 7, 868780000),
    (19, 9, 8, 877870000),
    (19, 9, 9, 888670000),
    (19, 9, 10, 678880000),
    (19, 9, 11, 788860000),
    (19, 9, 12, 886870000),
    (19, 9, 13, 878860000),
    (19, 9, 14, 788770000),
    (19, 9, 15, 886780000),
    (19, 9, 16, 878770000),
    (19, 9, 17, 887860000),
    (19, 9, 18, 867880000),
    (19, 9, 0, 878870000),
    (19, 9, 1, 788780000),
    (19, 9, 2, 888671000),
    (19, 9, 3, 878780000),
    (19, 9, 4, 887870000),
    (19, 9, 5, 886871000),
    (19, 9, 6, 688880000),
    (19, 9, 7, 887780000),
    (19, 9, 8, 778880000),
    (19, 9, 9, 888860000),
    (19, 9, 10, 868880000),
    (19, 9, 11, 867881000),
    (19, 9, 12, 888770000),
    (19, 9, 13, 887771000),
    (19, 9, 14, 877880000),
    (19, 9, 15, 888680000),
    (19, 9, 16, 868871000),
    (19, 9, 17, 788870000),
    (19, 9, 18, 886880000),
    (19, 9, 0, 887781000),
    (19, 9, 1, 778881000),
    (19, 9, 2, 888861000),
    (19, 9, 3, 868881000),
    (19, 9, 4, 788880000),
    (19, 9, 5, 888771000),
    (19, 9, 6, 878880000),
    (19, 9, 7, 877881000),
    (19, 9, 8, 888681000),
    (19, 9, 9, 868872000),
    (19, 9, 10, 887880000),
    (19, 9, 11, 886881000),
    (19, 9, 12, 878871000),
    (19, 9, 13, 788781000),
    (19, 9, 14, 888672000),
    (19, 9, 15, 888870000),
    (19, 9, 16, 887871000),
    (19, 9, 17, 886872000),
    (19, 9, 18, 888780000),
    (19, 9, 0, 877882000),
    (19, 9, 1, 888682000),
    (19, 9, 2, 888880000),
    (19, 9, 3, 887881000),
    (19, 9, 4, 886882000),
    (19, 9, 5, 878872000),
    (19, 9, 6, 788782000),
    (19, 9, 7, 888673000),
    (19, 9, 8, 888871000),
    (19, 9, 9, 887872000),
    (19, 9, 10, 886873000),
    (19, 9, 11, 888781000),
    (19, 9, 12, 887782000),
    (19, 9, 13, 778882000),
    (19, 9, 14, 888862000),
    (19, 9, 15, 868882000),
    (19, 9, 16, 788881000),
    (19, 9, 17, 888772000),
    (19, 9, 18, 878881000),
    (23, 7, 0, 8587000),
    (23, 7, 1, 8884000),
    (23, 7, 2, 8767000),
    (23, 7, 3, 8857000),
    (23, 7, 4, 6877000),
    (23, 7, 5, 7588000),
    (23, 7, 6, 7885000),
    (23, 7, 7, 7768000),
    (23, 7, 8, 8686000),
    (23, 7, 9, 8776000),
    (23, 7, 10, 8866000),
    (23, 7, 11, 6886000),
    (23, 7, 12, 7866100),
    (23, 7, 13, 7687000),
    (23, 7, 14, 7777000),
    (23, 7, 15, 7867000),
    (23, 7, 16, 8785000),
    (23, 7, 17, 8875000),
    (23, 7, 18, 8758000),
    (23, 7, 19, 8848000),
    (23, 7, 20, 6868000),
    (23, 7, 21, 7786000),
    (23, 7, 22, 7876000),
    (23, 7, 0, 7867100),
    (23, 7, 1, 7688000),
    (23, 7, 2, 7778000),
    (23, 7, 3, 7868000),
    (23, 7, 4, 8786000),
    (23, 7, 5, 8876000),
    (23, 7, 6, 7786100),
    (23, 7, 7, 7876100),
    (23, 7, 8, 8587100),
    (23, 7, 9, 7787000),
    (23, 7, 10, 7877000),
    (23, 7, 11, 8588000),
    (23, 7, 12, 8885000),
    (23, 7, 13, 8768000),
    (23, 7, 14, 8858000),
    (23, 7, 15, 6878000),
    (23, 7, 16, 8686100),
    (23, 7, 17, 7886000),
    (23, 7, 18, 8866100),
    (23, 7, 19, 8687000),
    (23, 7, 20, 8777000),
    (23, 7, 21, 8867000),
    (23, 7, 22, 6887000),
    (23, 7, 0, 8886000),
    (23, 7, 1, 8686200),
    (23, 7, 2, 7886100),
    (23, 7, 3, 8866200),
    (23, 7, 4, 8687100),
    (23, 7, 5, 7887000),
    (23, 7, 6, 8867100),
    (23, 7, 7, 8688000),
    (23, 7, 8, 8778000),
    (23, 7, 9, 8868000),
    (23, 7, 10, 6888000),
    (23, 7, 11, 7868100),
    (23, 7, 12, 8786100),
    (23, 7, 13, 8876100),
    (23, 7, 14, 7786200),
    (23, 7, 15, 8787000),
    (23, 7, 16, 8877000),
    (23, 7, 17, 7787100),
    (23, 7, 18, 7877100),
    (23, 7, 19, 8588100),
    (23, 7, 20, 7788000),
    (23, 7, 21, 7878000),
    (23, 7, 22, 8858100),
    (23, 7, 0, 8787100),
    (23, 7, 1, 8877100),
    (23, 7, 2, 7787200),
    (23, 7, 3, 8788000),
    (23, 7, 4, 8878000),
    (23, 7, 5, 7788100),
    (23, 7, 6, 7878100),
    (23, 7, 7, 8858200),
    (23, 7, 8, 8886100),
    (23, 7, 9, 8686300),
    (23, 7, 10, 7886200),
    (23, 7, 11, 8887000),
    (23, 7, 12, 8687200),
    (23, 7, 13, 7887100),
    (23, 7, 14, 8867200),
    (23, 7, 15, 8688100),
    (23, 7, 16, 7888000),
    (23, 7, 17, 8868100),
    (23, 7, 18, 6888100),
    (23, 7, 19, 7868200),
    (23, 7, 20, 8786200),
    (23, 7, 21, 8876200),
    (23, 7, 22, 7786300),
    (23, 7, 0, 8688200),
    (23, 7, 1, 7888100),
    (23, 7, 2, 8868200),
    (23, 7, 3, 6888200),
    (23, 7, 4, 7868300),
    (23, 7, 5, 8786300),
    (23, 7, 6, 8876300),
    (23, 7, 7, 7786400),
    (23, 7, 8, 8787200),
    (23, 7, 9, 8877200),
    (23, 7, 10, 7787300),
    (23, 7, 11, 8788100),
    (23, 7, 12, 8878100),
    (23, 7, 13, 7788200),
    (23, 7, 14, 7878200),
    (23, 7, 15, 8858300),
    (23, 7, 16, 8886200),
    (23, 7, 17, 8686400),
    (23, 7, 18, 7886300),
    (23, 7, 19, 8887100),
    (23, 7, 20, 8687300),
    (23, 7, 21, 7887200),
    (23, 7, 22, 8888000),
    (23, 8, 0, 88862000),
    (23, 8, 1, 86882000),
    (23, 8, 2, 77864000),
    (23, 8, 3, 78782000),
    (23, 8, 4, 78872000),
    (23, 8, 5, 87863000),
    (23, 8, 6, 88781000),
    (23, 8, 7, 88871000),
    (23, 8, 8, 68882000),
    (23, 8, 9, 77873000),
    (23, 8, 10, 86864000),
    (23, 8, 11, 78881000),
    (23, 8, 12, 87872000),
    (23, 8, 13, 88583000),
    (23, 8, 14, 88880000),
    (23, 8, 15, 88763000),
    (23, 8, 16, 77882000),
    (23, 8, 17, 86873000),
    (23, 8, 18, 78683000),
    (23, 8, 19, 87881000),
    (23, 8, 20, 78863000),
    (23, 8, 21, 88682000),
    (23, 8, 22, 88772000),
    (23, 8, 0, 87873000),
    (23, 8, 1, 88584000),
    (23, 8, 2, 88881000),
    (23, 8, 3, 88764000),
    (23, 8, 4, 77883000),
    (23, 8, 5, 86874000),
    (23, 8, 6, 78684000),
    (23, 8, 7, 87882000),
    (23, 8, 8, 78864000),
    (23, 8, 9, 88683000),
    (23, 8, 10, 88773000),
    (23, 8, 11, 88863000),
    (23, 8, 12, 86883000),
    (23, 8, 13, 77865000),
    (23, 8, 14, 78783000),
    (23, 8, 15, 78873000),
    (23, 8, 16, 87864000),
    (23, 8, 17, 88782000),
    (23, 8, 18, 88872000),
    (23, 8, 19, 68883000),
    (23, 8, 20, 77874000),
    (23, 8, 21, 86865000),
    (23, 8, 22, 78882000),
    (23, 8, 0, 86884000),
    (23, 8, 1, 77866000),
    (23, 8, 2, 78784000),
    (23, 8, 3, 78874000),
    (23, 8, 4, 87865000),
    (23, 8, 5, 88783000),
    (23, 8, 6, 88873000),
    (23, 8, 7, 68884000),
    (23, 8, 8, 77875000),
    (23, 8, 9, 86866000),
    (23, 8, 10, 78883000),
    (23, 8, 11, 87874000),
    (23, 8, 12, 88585000),
    (23, 8, 13, 88882000),
    (23, 8, 14, 88765000),
    (23, 8, 15, 77884000),
    (23, 8, 16, 86875000),
    (23, 8, 17, 78685000),
    (23, 8, 18, 87883000),
    (23, 8, 19, 78865000),
    (23, 8, 20, 88684000),
    (23, 8, 21, 88774000),
    (23, 8, 22, 88864000),
    (23, 8, 0, 88586000),
    (23, 8, 1, 88883000),
    (23, 8, 2, 88766000),
    (23, 8, 3, 77885000),
    (23, 8, 4, 86876000),
    (23, 8, 5, 78686000),
    (23, 8, 6, 87884000),
    (23, 8, 7, 78866000),
    (23, 8, 8, 88685000),
    (23, 8, 9, 88775000),
    (23, 8, 10, 88865000),
    (23, 8, 11, 86885000),
    (23, 8, 12, 77867000),
    (23, 8, 13, 78785000),
    (23, 8, 14, 78875000),
    (23, 8, 15, 87866000),
    (23, 8, 16, 88784000),
    (23, 8, 17, 88874000),
    (23, 8, 18, 68885000),
    (23, 8, 19, 77876000),
    (23, 8, 20, 86867000),
    (23, 8, 21, 78884000),
    (23, 8, 22, 87875000),
    (23, 8, 0, 77868000),
    (23, 8, 1, 78786000),
    (23, 8, 2, 78876000),
    (23, 8, 3, 87867000),
    (23, 8, 4, 88785000),
    (23, 8, 5, 88875000),
    (23, 8, 6, 68886000),
    (23, 8, 7, 77877000),
    (23, 8, 8, 86868000),
    (23, 8, 9, 78885000),
    (23, 8, 10, 87876000),
    (23, 8, 11, 88587000),
    (23, 8, 12, 88884000),
    (23, 8, 13, 88767000),
    (23, 8, 14, 77886000),
    (23, 8, 15, 86877000),
    (23, 8, 16, 78687000),
    (23, 8, 17, 87885000),
    (23, 8, 18, 78867000),
    (23, 8, 19, 88686000),
    (23, 8, 20, 88776000),
    (23, 8, 21, 88866000),
    (23, 8, 22, 86886000),
    (23, 9, 0, 786870000),
    (23, 9, 1, 778680000),
    (23, 9, 2, 778770000),
    (23, 9, 3, 778860000),
    (23, 9, 4, 888660000),
    (23, 9, 5, 888750000),
    (23, 9, 6, 888840000),
    (23, 9, 7, 886860000),
    (23, 9, 8, 878670000),
    (23, 9, 9, 878760000),
    (23, 9, 10, 878850000),
    (23, 9, 11, 787860000),
    (23, 9, 12, 868680000),
    (23, 9, 13, 868770000),
    (23, 9, 14, 868860000),
    (23, 9, 15, 688860000),
    (23, 9, 16, 887670000),
    (23, 9, 17, 887760000),
    (23, 9, 18, 887850000),
    (23, 9, 19, 885870000),
    (23, 9, 20, 788670000),
    (23, 9, 21, 788760000),
    (23, 9, 22, 788850000),
    (23, 9, 0, 888760000),
    (23, 9, 1, 888850000),
    (23, 9, 2, 886870000),
    (23, 9, 3, 878680000),
    (23, 9, 4, 878770000),
    (23, 9, 5, 878860000),
    (23, 9, 6, 787870000),
    (23, 9, 7, 885871000),
    (23, 9, 8, 868780000),
    (23, 9, 9, 868870000),
    (23, 9, 10, 688870000),
    (23, 9, 11, 887680000),
    (23, 9, 12, 887770000),
    (23, 9, 13, 887860000),
    (23, 9, 14, 885880000),
    (23, 9, 15, 788680000),
    (23, 9, 16, 788770000),
    (23, 9, 17, 788860000),
    (23, 9, 18, 786880000),
    (23, 9, 19, 878671000),
    (23, 9, 20, 778780000),
    (23, 9, 21, 778870000),
    (23, 9, 22, 888670000),
    (23, 9, 0, 878870000),
    (23, 9, 1, 787880000),
    (23, 9, 2, 885881000),
    (23, 9, 3, 788681000),
    (23, 9, 4, 868880000),
    (23, 9, 5, 688880000),
    (23, 9, 6, 786881000),
    (23, 9, 7, 887780000),
    (23, 9, 8, 887870000),
    (23, 9, 9, 778871000),
    (23, 9, 10, 888671000),
    (23, 9, 11, 788780000),
    (23, 9, 12, 788870000),
    (23, 9, 13, 886871000),
    (23, 9, 14, 878681000),
    (23, 9, 15, 878771000),
    (23, 9, 16, 778880000),
    (23, 9, 17, 888680000),
    (23, 9, 18, 888770000),
    (23, 9, 19, 888860000),
    (23, 9, 20, 886880000),
    (23, 9, 21, 688871000),
    (23, 9, 22, 878780000),
    (23, 9, 0, 788871000),
    (23, 9, 1, 886872000),
    (23, 9, 2, 878682000),
    (23, 9, 3, 887880000),
    (23, 9, 4, 778881000),
    (23, 9, 5, 888681000),
    (23, 9, 6, 888771000),
    (23, 9, 7, 788880000),
    (23, 9, 8, 886881000),
    (23, 9, 9, 688872000),
    (23, 9, 10, 878781000),
    (23, 9, 11, 878871000),
    (23, 9, 12, 787881000),
    (23, 9, 13, 888780000),
    (23, 9, 14, 888870000),
    (23, 9, 15, 868881000),
    (23, 9, 16, 688881000),
    (23, 9, 17, 786882000),
    (23, 9, 18, 878880000),
    (23, 9, 19, 887871000),
    (23, 9, 20, 778872000),
    (23, 9, 21, 888672000),
    (23, 9, 22, 788781000),
    (23, 9, 0, 787882000),
    (23, 9, 1, 888781000),
    (23, 9, 2, 888871000),
    (23, 9, 3, 868882000),
    (23, 9, 4, 688882000),
    (23, 9, 5, 786883000),
    (23, 9, 6, 878881000),
    (23, 9, 7, 887872000),
    (23, 9, 8, 778873000),
    (23, 9, 9, 888880000),
    (23, 9, 10, 788782000),
    (23, 9, 11, 788872000),
    (23, 9, 12, 886873000),
    (23, 9, 13, 878683000),
    (23, 9, 14, 887881000),
    (23, 9, 15, 778882000),
    (23, 9, 16, 888682000),
    (23, 9, 17, 888772000),
    (23, 9, 18, 788881000),
    (23, 9, 19, 886882000),
    (23, 9, 20, 688873000),
    (23, 9, 21, 878782000),
    (23, 9, 22, 878872000)
  ]
/-! ## A077754Cert (verbatim, options per-theorem) -/

/-! ## Certificats bitmap A077754 - module compile separement

    Isole du fichier maitre pour disposer du plafond memoire
    kernel complet en processus frais (le `decide` monolithique
    sur ~1656 elements explosait la reserve accumulee par
    l'elaboration des ~1600 lignes precedentes du fichier
    principal). `checkCoverB` evalue la couverture de la somme
    de Minkowski sur un bitmap `Nat` (bit r = residu r mod M) -
    `decide` peu cher en kernel (arithmetique GMP),
    contrairement a l'evaluation directe de `Finset (ZMod M)`. -/

/-- les elements {2,5}-smooth de X : 16 signes. -/
def Xsmooth25 : List ℤ :=
  [1, 2, 4, 8, 10, 20, 32, 40, -1, -2, -4, -8, -10, -20, -32, -40]

/-- les elements {2,3,5}-smooth de X : 28 signes. -/
def Xsmooth235 : List ℤ :=
  [1, 2, 3, 4, 8, 9, 10, 12, 18, 20, 24, 30, 32, 40,
   -1, -2, -3, -4, -8, -9, -10, -12, -18, -20, -24, -30, -32, -40]

/-- residu canonique de `x : Int` dans `[0, M)` en `Nat`. -/
def xres (M : Nat) (x : Int) : Nat := (((x % (M : Int)) + M) % M).toNat

/-- etage `j` en residus `Nat` (coefficient `(9/g)*10^{3j} mod M`). -/
def stageRes (M j g : Nat) (xs : List Int) : List Nat :=
  let c := ((9 / g) * 10 ^ (3 * j)) % M
  (xs.map (fun x => (c * xres M x) % M)).eraseDups

/-- positions `< M` a bit `1`. -/
def setBits (M : Nat) (bits : Nat) : List Nat :=
  (List.range M).filter fun r => bits.testBit r

namespace A084030Bitmap

private def rotate (M acc s : ℕ) : ℕ :=
  let shift := s % M
  let bits := acc % (2 ^ M)
  ((bits <<< shift) ||| (bits >>> (M - shift))) % (2 ^ M)

private theorem rotate_bit {M acc s r : ℕ} (hr : r < M) :
    (rotate M acc s).testBit r =
      acc.testBit (if s % M ≤ r then r - s % M else M - s % M + r) := by
  have hs := Nat.mod_lt s (by omega : 0 < M)
  unfold rotate
  simp only [Nat.testBit_mod_two_pow, hr, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]
  by_cases h : s % M ≤ r
  · have h₁ : r - s % M < M := by omega
    have h₂ : ¬M - s % M + r < M := by omega
    simp [h, h₁, h₂]
  · have h₂ : M - s % M + r < M := by omega
    simp [h, h₂]

private theorem rotation_index {M t s r : ℕ} (ht : t < M) (hr : r < M) :
    (t + s) % M = r ↔ t = (if s % M ≤ r then r - s % M else M - s % M + r) := by
  have hs := Nat.mod_lt s (by omega : 0 < M)
  rw [Nat.add_mod t s, Nat.mod_eq_of_lt ht]
  by_cases h : t + s % M < M
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ t + s % M),
      Nat.mod_eq_of_lt (by omega : t + s % M - M < M)]
    split_ifs <;> omega

private theorem rotation_index_lt {M s r : ℕ} (hr : r < M) :
    (if s % M ≤ r then r - s % M else M - s % M + r) < M := by
  have hs := Nat.mod_lt s (by omega : 0 < M)
  split_ifs <;> omega

private theorem rotate_spec {M acc s r : ℕ} (hr : r < M) :
    (rotate M acc s).testBit r = true ↔
      ∃ t, t < M ∧ acc.testBit t = true ∧ (t + s) % M = r := by
  rw [rotate_bit hr]
  constructor
  · intro h
    have ht := rotation_index_lt (s := s) hr
    exact ⟨_, ht, h, (rotation_index ht hr).2 rfl⟩
  · rintro ⟨t, ht, h, hmod⟩
    rwa [← (rotation_index ht hr).1 hmod]

/-- Add the covered residue set and each of its cyclic shifts in one pass. -/
def step (M acc : ℕ) (stage : List ℕ) : ℕ :=
  stage.foldl (fun bits s => bits ||| rotate M acc s) acc

private theorem step_fold {M acc r : ℕ} (hr : r < M) (stage : List ℕ) (seed : ℕ) :
    (stage.foldl (fun bits s => bits ||| rotate M acc s) seed).testBit r = true ↔
      seed.testBit r = true ∨ ∃ s ∈ stage, ∃ t, t < M ∧ acc.testBit t = true ∧ (t + s) % M = r := by
  induction stage generalizing seed with
  | nil => simp
  | cons s stage ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true_iff, rotate_spec hr]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem step_spec {M acc r : ℕ} (hr : r < M) (stage : List ℕ) :
    (step M acc stage).testBit r = true ↔
      acc.testBit r = true ∨ ∃ s ∈ stage, ∃ t, t < M ∧ acc.testBit t = true ∧ (t + s) % M = r :=
  step_fold hr stage acc

end A084030Bitmap


/-- Add each residue in the stage by a cyclic shift of the covered bitmap. -/
def step (M : Nat) (acc : Nat) (stage : List Nat) : Nat :=
  A084030Bitmap.step M acc stage

/-- `jmax` etages depuis le bit `0`. -/
def coverBits (M g : Nat) (xs : List Int) (jmax : Nat) : Nat :=
  (List.range jmax).foldl (fun acc j => step M acc (stageRes M (j+1) g xs)) 1

/-- certificat bitmap : tous les bits `< M` poses. -/
def checkCoverB (M g : Nat) (xs : List Int) (jmax : Nat) : Bool :=
  coverBits M g xs jmax == (1 <<< M) - 1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cA : ((List.range' 1 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cB : ((List.range' 13 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cC : ((List.range' 25 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cD : ((List.range' 37 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cE : ((List.range' 49 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cF : ((List.range' 61 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cG : ((List.range' 73 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cH : ((List.range' 85 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cI : ((List.range' 97 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cJ : ((List.range' 109 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cK : ((List.range' 121 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cL : ((List.range' 133 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cM : ((List.range' 145 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cN : ((List.range' 157 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cO : ((List.range' 169 12).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem aux_cP : ((List.range' 181 4).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
/-- Couverture machine : pour M <= 184 coprime a 10 (les cas
    realisables : g in {1,3,9} avec 3 non|M quand g < 9), la
    somme de 6 etages couvre tout ZMod M. -/
theorem stage_cover_small_aux :
    ((List.range' 1 184).all fun M =>
      (!(Nat.gcd M 10 == 1)) ||
      ((!(Nat.gcd M 3 == 1)) ||
        ((checkCoverB M 1 Xsmooth235 6) &&
          (checkCoverB M 3 Xsmooth25 6))) &&
      (checkCoverB M 9 Xsmooth25 6)) = true := by
  have hsplit : List.range' 1 184 =
      List.range' 1 12 ++ List.range' 13 12 ++ List.range' 25 12 ++ List.range' 37 12 ++ List.range' 49 12 ++ List.range' 61 12 ++ List.range' 73 12 ++ List.range' 85 12 ++ List.range' 97 12 ++ List.range' 109 12 ++ List.range' 121 12 ++ List.range' 133 12 ++ List.range' 145 12 ++ List.range' 157 12 ++ List.range' 169 12 ++ List.range' 181 4 := by
    decide
  rw [hsplit, List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append,
      List.all_append, aux_cA, aux_cB, aux_cC, aux_cD, aux_cE, aux_cF, aux_cG, aux_cH, aux_cI, aux_cJ, aux_cK, aux_cL, aux_cM, aux_cN, aux_cO, aux_cP]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem auxp_cA : ((List.range' 1 414).all fun m =>
      (!(Nat.gcd m 10 == 1)) ||
      (decide (m = 11)) || (decide (m = 19)) || (decide (m = 23)) ||
      (!(decide (m / Nat.gcd 9 m ≤ 184))) ||
      ((List.range (m / 27 + 2)).any fun k =>
        checkCoverB (m / Nat.gcd 9 m) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k))
    = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem auxp_cB : ((List.range' 415 414).all fun m =>
      (!(Nat.gcd m 10 == 1)) ||
      (decide (m = 11)) || (decide (m = 19)) || (decide (m = 23)) ||
      (!(decide (m / Nat.gcd 9 m ≤ 184))) ||
      ((List.range (m / 27 + 2)).any fun k =>
        checkCoverB (m / Nat.gcd 9 m) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k))
    = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem auxp_cC : ((List.range' 829 414).all fun m =>
      (!(Nat.gcd m 10 == 1)) ||
      (decide (m = 11)) || (decide (m = 19)) || (decide (m = 23)) ||
      (!(decide (m / Nat.gcd 9 m ≤ 184))) ||
      ((List.range (m / 27 + 2)).any fun k =>
        checkCoverB (m / Nat.gcd 9 m) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k))
    = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem auxp_cD : ((List.range' 1243 414).all fun m =>
      (!(Nat.gcd m 10 == 1)) ||
      (decide (m = 11)) || (decide (m = 19)) || (decide (m = 23)) ||
      (!(decide (m / Nat.gcd 9 m ≤ 184))) ||
      ((List.range (m / 27 + 2)).any fun k =>
        checkCoverB (m / Nat.gcd 9 m) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k))
    = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
/-- Certificat machine : pour tout m <= 1656 premier a 10 hors
    {11,19,23} avec M = m / gcd(9,m) <= 184, il existe
    k <= m/27+1 etages couvrant ZMod M. -/
theorem stage_cover_small_aux' :
    ((List.range' 1 1656).all fun m =>
      (!(Nat.gcd m 10 == 1)) ||
      (decide (m = 11)) || (decide (m = 19)) || (decide (m = 23)) ||
      (!(decide (m / Nat.gcd 9 m ≤ 184))) ||
      ((List.range (m / 27 + 2)).any fun k =>
        checkCoverB (m / Nat.gcd 9 m) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k))
    = true := by
  have hsplit : List.range' 1 1656 =
      List.range' 1 414 ++ List.range' 415 414 ++ List.range' 829 414 ++ List.range' 1243 414 := by
    decide
  rw [hsplit, List.all_append, List.all_append,
      List.all_append, auxp_cA, auxp_cB, auxp_cC, auxp_cD]
  decide
/-! ## A077754 (verbatim, imports stripped) -/


open scoped Pointwise

/- A077754 / Murthy - formalisation complète prouvée.
   Théorème : tout n hors {1,2,5,11} ∪ 10ℕ admet un multiple
   N ≥ 10 à chiffres tous non nuls et σ₁₀(N) = n. -/

def sigma10 (N : ℕ) : ℕ := (Nat.digits 10 N).sum
def allNonzero (N : ℕ) : Bool := (Nat.digits 10 N).all (· ≠ 0)
def exceptions (n : ℕ) : Prop := n ∈ ({1,2,5,11} : Set ℕ) ∨ 10 ∣ n

/-- Étape 0 : tout multiple de 10 contient le chiffre 0. -/
theorem exc_10 (n : ℕ) (hn : 10 ∣ n) (N : ℕ) (hN : n ∣ N) (h10 : N ≥ 10) :
    allNonzero N = false := by
  have hmod : N % 10 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hn hN)
  have hN0 : N ≠ 0 := by omega
  rw [allNonzero, List.all_eq_false]
  refine ⟨0, ?_, by simp⟩
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < N), hmod]
  simp

/-- Auxiliaire : N ≥ 10 à chiffres non nuls ⇒ σ ≥ dernier
    chiffre + 1 (le préfixe est non vide et tout chiffre ≥ 1). -/
theorem sigma_ge_last_add_one (N : ℕ) (h10 : N ≥ 10) (h : allNonzero N) :
    sigma10 N ≥ N % 10 + 1 := by
  have hN0 : 0 < N := by omega
  rw [allNonzero, Nat.digits_def' (by norm_num) hN0,
      List.all_eq_true] at h
  have hq : Nat.digits 10 (N / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [sigma10, Nat.digits_def' (by norm_num) hN0]
  cases hD : Nat.digits 10 (N / 10) with
  | nil => exact absurd hD hq
  | cons d ds =>
    have hdm : d ∈ N % 10 :: Nat.digits 10 (N / 10) := by
      rw [hD]; simp
    have hd : d ≥ 1 :=
      Nat.pos_iff_ne_zero.mpr (of_decide_eq_true (h d hdm))
    rw [List.sum_cons, List.sum_cons]
    omega

/-- n = 1 : impossible (σ ≥ 2). -/
theorem exc_1 (N : ℕ) (h10 : N ≥ 10) (h : allNonzero N) :
    sigma10 N ≠ 1 := by
  have hs := sigma_ge_last_add_one N h10 h
  have hdig : N % 10 ∈ Nat.digits 10 N := by
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < N)]; simp
  rw [allNonzero, List.all_eq_true] at h
  have h0 : N % 10 ≥ 1 := Nat.pos_iff_ne_zero.mpr (of_decide_eq_true (h (N % 10) hdig))
  omega

/-- n = 2 : le dernier chiffre est pair et non nul ⇒ ≥ 2,
    donc σ ≥ 3. -/
theorem exc_2 (N : ℕ) (hN : 2 ∣ N) (h10 : N ≥ 10) (h : allNonzero N) :
    sigma10 N ≠ 2 := by
  have hs := sigma_ge_last_add_one N h10 h
  have hdig : N % 10 ∈ Nat.digits 10 N := by
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < N)]; simp
  rw [allNonzero, List.all_eq_true] at h
  have h0 : N % 10 ≠ 0 := by
    have := h (N % 10) hdig; simpa using this
  have hpar : N % 10 % 2 = 0 := by omega
  omega

/-- n = 5 : multiple finit par 0 ou 5 ; non nul ⇒ finit par
    5, et ≥ 2 chiffres ⇒ σ ≥ 6. -/
theorem exc_5 (N : ℕ) (hN : 5 ∣ N) (h10 : N ≥ 10) (h : allNonzero N) :
    sigma10 N ≠ 5 := by
  have hs := sigma_ge_last_add_one N h10 h
  have hdig : N % 10 ∈ Nat.digits 10 N := by
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < N)]; simp
  rw [allNonzero, List.all_eq_true] at h
  have h0 : N % 10 ≠ 0 := by
    have := h (N % 10) hdig; simpa using this
  have h5 : N % 10 % 5 = 0 := by omega
  have hge : N % 10 ≥ 5 := by omega
  omega

/-- Borne faible : |somme alternée| ≤ somme (éléments ≥ 0). -/
lemma abs_altSum_le_sum (l : List ℤ) (h : ∀ x ∈ l, 0 ≤ x) :
    |l.alternatingSum| ≤ l.sum := by
  induction l using List.alternatingSum.induct with
  | case1 => simp
  | case2 a =>
    have := h a (by simp); simp [abs_of_nonneg this]
  | case3 a b rest ih =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => h x (by simp [hx])
    have habs := ih hrest
    simp only [List.alternatingSum, List.sum_cons]
    calc |a + -b + rest.alternatingSum|
        ≤ |a + -b| + |rest.alternatingSum| := abs_add_le _ _
      _ ≤ (a + b) + rest.sum :=
          add_le_add (by rw [abs_le]; omega) habs
      _ = a + (b + rest.sum) := by ring

/-- Borne forte : ≥ 2 éléments tous ≥ 1 ⇒ |alt| ≤ somme − 2. -/
lemma abs_altSum_le_sum_sub_two (l : List ℤ) (h : ∀ x ∈ l, 1 ≤ x)
    (hlen : l.length ≥ 2) :
    |l.alternatingSum| ≤ l.sum - 2 := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => by
      have := h x (by simp [hx]); omega
    have habs := abs_altSum_le_sum rest hrest
    simp only [List.alternatingSum, List.sum_cons]
    calc |a + -b + rest.alternatingSum|
        ≤ |a + -b| + |rest.alternatingSum| := abs_add_le _ _
      _ ≤ (a + b - 2) + rest.sum :=
          add_le_add (by rw [abs_le]; omega) habs
      _ = a + (b + rest.sum) - 2 := by ring

/-- n = 11 : obstruction de la somme alternee. -/
theorem exc_11 (N : ℕ) (hN : 11 ∣ N) (h10 : N ≥ 10) (h : allNonzero N) :
    sigma10 N ≠ 11 := by
  intro hσ
  rw [allNonzero, List.all_eq_true] at h
  have hA := Nat.eleven_dvd_iff.mp hN
  have hall : ∀ x ∈ (Nat.digits 10 N).map (fun n : ℕ => (n : ℤ)), 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨d, hd, hdx⟩ := hx
    rw [← hdx]
    have hd0 : d ≠ 0 := of_decide_eq_true (h d hd)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hd0)
  have hlen : ((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).length ≥ 2 := by
    have e : ((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).length
        = (Nat.digits 10 N).length := List.length_map _
    have hlog : Nat.log 10 N ≥ 1 :=
      Nat.le_log_of_pow_le (by norm_num) (by simpa using h10)
    have hlen' := Nat.length_digits 10 N (by norm_num) (by omega : N ≠ 0)
    omega
  have habs := abs_altSum_le_sum_sub_two _ hall hlen
  have hsum : ((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).sum
      = (sigma10 N : ℤ) := by
    have hmap : ∀ l : List ℕ,
        ((l.map (fun n : ℕ => (n : ℤ))).sum : ℤ) = l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]
    rw [sigma10]; exact hmap _
  have hmod : 2 ∣ (((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).sum
      - ((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).alternatingSum) := by
    have hp : ∀ l : List ℤ, 2 ∣ (l.sum - l.alternatingSum) := by
      intro l
      induction l using List.alternatingSum.induct with
      | case1 => simp
      | case2 a => simp [List.alternatingSum]
      | case3 a b rest ih =>
        obtain ⟨k, hk⟩ := ih
        use k + b
        simp only [List.alternatingSum, List.sum_cons]
        omega
    exact hp _
  obtain ⟨k, hk⟩ := hA
  obtain ⟨k2, hk2⟩ := hmod
  rw [hσ] at hsum
  have hb : |((Nat.digits 10 N).map (fun n : ℕ => (n : ℤ))).alternatingSum|
      ≤ 9 := by omega
  rw [abs_le] at hb
  omega

/-- Lemme du bloc bas (partie 2^a) : pour tout a >= 1 il existe
    B a a chiffres, tous dans {1,2}, divisible par 2^a, et
    sigma(B) <= 2a. Construction B_{a+1} = B_a + c.10^a,
    c dans {1,2} choisi par la parite de B_a / 2^a. -/
theorem lowBlock2 (a : ℕ) (ha : 1 ≤ a) :
    ∃ B : ℕ, 2 ^ a ∣ B ∧ (Nat.digits 10 B).length = a ∧
      (∀ d ∈ Nat.digits 10 B, d = 1 ∨ d = 2) ∧ sigma10 B ≤ 2 * a := by
  induction a with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨2, ?_, ?_, ?_, ?_⟩
      · norm_num
      · norm_num [Nat.digits, Nat.digitsAux]
      · intro d hd
        have : Nat.digits 10 2 = [2] := by norm_num [Nat.digits, Nat.digitsAux]
        rw [this] at hd
        simp at hd
        exact Or.inr hd
      · norm_num [sigma10, Nat.digits, Nat.digitsAux]
    · obtain ⟨B, hdiv, hlen, hdig, hsum⟩ := ih hk
      set t := B / 2 ^ k with ht
      set c := if t % 2 = 0 then 2 else 1 with hc
      have hcpos : 0 < c := by unfold c; split <;> norm_num
      have hclt : c < 10 := by unfold c; split <;> norm_num
      have hcmem : c = 1 ∨ c = 2 := by
        unfold c; split <;> simp
      have hBt : B = t * 2 ^ k := (Nat.div_mul_cancel hdiv).symm
      have h10k : (10 : ℕ) ^ k = 2 ^ k * 5 ^ k := by
        rw [← Nat.mul_pow]
      have hpar : 2 ∣ t + c * 5 ^ k := by
        unfold c
        split_ifs with hev
        · exact ⟨t / 2 + 5 ^ k, by omega⟩
        · have h5 : (5 : ℕ) ^ k % 2 = 1 := by
            have ho : Odd ((5 : ℕ) ^ k) := Odd.pow (by decide)
            exact Nat.odd_iff.mp ho
          have ht2 : t % 2 = 1 := by omega
          refine ⟨(t + 5 ^ k) / 2, ?_⟩
          omega
      have hd : Nat.digits 10 (B + c * 10 ^ k)
          = Nat.digits 10 B ++ [c] := by
        have h := Nat.digits_append_digits (b := 10) (m := c) (n := B)
          (by norm_num)
        rw [hlen] at h
        have hdc : Nat.digits 10 c = [c] :=
          Nat.digits_of_lt 10 c (by omega) hclt
        rw [hdc, mul_comm (10 ^ k) c] at h
        exact h.symm
      refine ⟨B + c * 10 ^ k, ?_, ?_, ?_, ?_⟩
      · rw [hBt, h10k]
        have hE : t * 2 ^ k + c * (2 ^ k * 5 ^ k)
            = 2 ^ k * (t + c * 5 ^ k) := by ring
        rw [hE]
        obtain ⟨w, hw⟩ := hpar
        rw [hw]
        exact ⟨w, by ring⟩
      · rw [hd, List.length_append, List.length_singleton, hlen]
      · rw [hd]
        intro d hd'
        rw [List.mem_append] at hd'
        rcases hd' with h1 | h2
        · exact hdig d h1
        · rw [List.mem_singleton] at h2
          rw [h2]; exact hcmem
      · rw [sigma10, hd, List.sum_append, List.sum_singleton]
        rw [sigma10] at hsum
        have hc2 : c ≤ 2 := by unfold c; split <;> norm_num
        omega

/-- Lemme du bloc bas (partie 5^b) : pour tout b >= 1 il existe
    B a b chiffres, tous dans {1,..,5}, divisible par 5^b, et
    sigma(B) <= 5b. Construction B_{b+1} = B_b + c.10^b,
    c dans {1,..,5} choisi modulo 5. -/
theorem lowBlock5 (b : ℕ) (hb : 1 ≤ b) :
    ∃ B : ℕ, 5 ^ b ∣ B ∧ (Nat.digits 10 B).length = b ∧
      (∀ d ∈ Nat.digits 10 B, 1 ≤ d ∧ d ≤ 5) ∧ sigma10 B ≤ 5 * b := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨5, ?_, ?_, ?_, ?_⟩
      · norm_num
      · norm_num [Nat.digits, Nat.digitsAux]
      · intro d hd
        have : Nat.digits 10 5 = [5] := by norm_num [Nat.digits, Nat.digitsAux]
        rw [this] at hd; simp at hd; omega
      · norm_num [sigma10, Nat.digits, Nat.digitsAux]
    · obtain ⟨B, hdiv, hlen, hdig, hsum⟩ := ih hk
      set t := B / 5 ^ k with ht
      set w := t * 2 ^ (3 * k) % 5 with hw
      have hwlt : w < 5 := Nat.mod_lt _ (by norm_num)
      set c := 5 - w with hcdef
      have hcpos : 0 < c := by omega
      have hcle : c ≤ 5 := by omega
      have hclt : c < 10 := by omega
      have hBt : B = t * 5 ^ k := (Nat.div_mul_cancel hdiv).symm
      have h10k : (10 : ℕ) ^ k = 5 ^ k * 2 ^ k := by
        rw [← Nat.mul_pow]
      have h2k : (2 : ZMod 5) ^ (3 * k) * (2 : ZMod 5) ^ k = 1 := by
        rw [← pow_add]
        have : 3 * k + k = 4 * k := by ring
        rw [this, pow_mul]
        have h16 : ((2 : ZMod 5) ^ 4) = 1 := by decide
        rw [h16, one_pow]
      have hwz : (w : ZMod 5) = (t : ZMod 5) * (2 : ZMod 5) ^ (3 * k) := by
        have e : (w : ZMod 5) = ((t * 2 ^ (3 * k) : ℕ) : ZMod 5) := by
          rw [ZMod.natCast_eq_natCast_iff, hw]
          exact Nat.mod_modEq _ _
        calc (w : ZMod 5) = ((t * 2 ^ (3 * k) : ℕ) : ZMod 5) := e
        _ = (t : ZMod 5) * (2 : ZMod 5) ^ (3 * k) := by push_cast; rfl
      have hcz : (c : ZMod 5) = -(w : ZMod 5) := by
        have hcw : c + w = 5 := by omega
        have h2 := congrArg (Nat.cast : ℕ → ZMod 5) hcw
        push_cast at h2
        have h5z : (5 : ZMod 5) = 0 := by decide
        rw [h5z] at h2
        exact eq_neg_of_add_eq_zero_left h2
      have key : ((t : ZMod 5) + (c : ZMod 5) * (2 : ZMod 5) ^ k) = 0 := by
        calc (t : ZMod 5) + (c : ZMod 5) * (2 : ZMod 5) ^ k
            = (t : ZMod 5) + (-(w : ZMod 5)) * (2 : ZMod 5) ^ k := by
              rw [hcz]
          _ = (t : ZMod 5) - (t * (2 : ZMod 5) ^ (3 * k))
                * (2 : ZMod 5) ^ k := by rw [hwz]; ring
          _ = (t : ZMod 5) - t * ((2 : ZMod 5) ^ (3 * k)
                * (2 : ZMod 5) ^ k) := by ring
          _ = (t : ZMod 5) - t * 1 := by rw [h2k]
          _ = 0 := by ring
      have hpar : 5 ∣ t + c * 2 ^ k := by
        have h2 : ((t + c * 2 ^ k : ℕ) : ZMod 5) = 0 := by
          push_cast; exact key
        exact (CharP.cast_eq_zero_iff (ZMod 5) 5 _).mp h2
      have hd : Nat.digits 10 (B + c * 10 ^ k)
          = Nat.digits 10 B ++ [c] := by
        have h := Nat.digits_append_digits (b := 10) (m := c) (n := B)
          (by norm_num)
        rw [hlen] at h
        have hdc : Nat.digits 10 c = [c] :=
          Nat.digits_of_lt 10 c (by omega) hclt
        rw [hdc, mul_comm (10 ^ k) c] at h
        exact h.symm
      refine ⟨B + c * 10 ^ k, ?_, ?_, ?_, ?_⟩
      · rw [hBt, h10k]
        have hE : t * 5 ^ k + c * (5 ^ k * 2 ^ k)
            = 5 ^ k * (t + c * 2 ^ k) := by ring
        rw [hE]
        obtain ⟨w2, hw2⟩ := hpar
        rw [hw2]
        exact ⟨w2, by ring⟩
      · rw [hd, List.length_append, List.length_singleton, hlen]
      · rw [hd]
        intro d hd'
        rw [List.mem_append] at hd'
        rcases hd' with h1 | h2
        · exact hdig d h1
        · rw [List.mem_singleton] at h2
          rw [h2]; omega
      · rw [sigma10, hd, List.sum_append, List.sum_singleton]
        rw [sigma10] at hsum
        omega

/-- La grille d echange : x = d1 + 11 d2, d_i in [-4,4],
    |d1+d2| <= 4, x =/= 0. |X| = 60 (decidable). -/
def Xgrid : List ℤ :=
  (((List.range 9).map fun (i : ℕ) => (i : ℤ) - 4).product
    ((List.range 9).map fun (i : ℕ) => (i : ℤ) - 4)).filterMap
    fun p =>
      if -4 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 4 ∧ p.1 + 11 * p.2 ≠ 0
      then some (p.1 + 11 * p.2) else none

/-- |X| = 60 et listes d unites {2,5}-smooth / {2,3,5}-smooth.
    [T-Lean] par calcul natif. -/
theorem Xgrid_card : Xgrid.length = 60 := by decide

/-- les elements {2,5}-smooth de X : 16 signes. -/
theorem Xsmooth25_sub : ∀ x ∈ Xsmooth25, x ∈ Xgrid := by decide

theorem Xsmooth235_sub : ∀ x ∈ Xsmooth235, x ∈ Xgrid := by decide

/-- Concatenation sans retenue : N = B + 10^d.H avec
    d = nb de chiffres de B (B /= 0) se decompose en
    digits N = digits B ++ digits H. -/
theorem digits_concat (B H : ℕ) (hB : B ≠ 0) :
    Nat.digits 10 (B + 10 ^ (Nat.digits 10 B).length * H)
      = Nat.digits 10 B ++ Nat.digits 10 H := by
  have h := Nat.digits_append_digits (b := 10) (m := H) (n := B)
    (by norm_num)
  exact h.symm

/-- sigma se distribue sur la concatenation. -/
theorem sigma_concat (B H : ℕ) (hB : B ≠ 0) :
    sigma10 (B + 10 ^ (Nat.digits 10 B).length * H)
      = sigma10 B + sigma10 H := by
  rw [sigma10, digits_concat B H hB, List.sum_append]; rfl

/-- nonnul se distribue sur la concatenation. -/
theorem nonzero_concat (B H : ℕ) (hB : B ≠ 0) :
    allNonzero (B + 10 ^ (Nat.digits 10 B).length * H)
      = (allNonzero B && allNonzero H) := by
  simp only [allNonzero, digits_concat B H hB, List.all_append]

/-- Echange equilibre sur un triple {10^{3i},10^{3i+1},10^{3i+2}}
    avec d0 = -(d1+d2) : la valeur change de 9.10^{3i}.(d1+11d2). -/
theorem exchange_value (i : ℕ) (d1 d2 : ℤ) :
    (10 : ℤ) ^ (3 * i) * (-(d1 + d2))
      + (10 : ℤ) ^ (3 * i + 1) * d1
      + (10 : ℤ) ^ (3 * i + 2) * d2
      = 9 * (10 : ℤ) ^ (3 * i) * (d1 + 11 * d2) := by
  ring

/-- Theoreme de Chowla (1935) : dans Z/k, si 0 in B et tout
    autre element de B est une unite, alors
    |A+B| >= min(k, |A|+|B|-1). Preuve e-transform. -/
theorem chowla (k : ℕ) [NeZero k] (A B : Finset (ZMod k))
    (hA : A.Nonempty) (h0 : 0 ∈ B) (hu : ∀ b ∈ B, b = 0 ∨ IsUnit b) :
    min k (A.card + B.card - 1) ≤ (A + B).card := by
  suffices H : ∀ n : ℕ, ∀ (A B : Finset (ZMod k)), B.card ≤ n →
      A.Nonempty → 0 ∈ B → (∀ b ∈ B, b = 0 ∨ IsUnit b) →
      min k (A.card + B.card - 1) ≤ (A + B).card by
    exact H B.card A B le_rfl hA h0 hu
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro A B hBn hA h0 hu
  -- cas trivial : A + B atteint deja la taille du groupe
  rcases lt_or_ge (A + B).card k with hcase | hcase
  swap
  · exact le_trans (min_le_left _ _) hcase
  by_cases hfull : ∃ a0 ∈ A, ∃ b0 ∈ B, b0 ≠ 0 ∧ a0 + b0 ∉ A
  · -- etape e-transform : on fait decroitre |B|
    obtain ⟨a0, ha0, b0, hb0, hb0n, hnotin⟩ := hfull
    set T := Finset.addDysonETransform a0 (A, B) with hTdef
    have hTcard := Finset.addDysonETransform.card a0 (A, B)
    have hTsub := Finset.addDysonETransform.subset a0 (A, B)
    have hT1 : T.1 = A ∪ (a0 +ᵥ B) := rfl
    have hT2 : T.2 = B ∩ ((-a0) +ᵥ A) := rfl
    have h0' : (0 : ZMod k) ∈ T.2 := by
      rw [hT2, Finset.mem_inter]
      refine ⟨h0, ?_⟩
      change 0 ∈ A.image (fun x => -a0 +ᵥ x)
      rw [Finset.mem_image]
      exact ⟨a0, ha0, by simp⟩
    have hb0' : b0 ∉ T.2 := by
      rw [hT2, Finset.mem_inter]
      rintro ⟨-, h⟩
      change b0 ∈ A.image (fun x => -a0 +ᵥ x) at h
      rw [Finset.mem_image] at h
      obtain ⟨a, ha, hva⟩ := h
      apply hnotin
      have haeq : a = a0 + b0 := by
        rw [vadd_eq_add] at hva
        have hc : a0 + (-a0 + a) = a := by
          rw [← add_assoc, add_neg_cancel, zero_add]
        rw [hva] at hc; rw [← hc]
      rwa [← haeq]
    have hB'lt : T.2.card < B.card := by
      apply Finset.card_lt_card
      exact ⟨hT2.symm ▸ Finset.inter_subset_left, fun h => hb0' (h hb0)⟩
    have hu' : ∀ b ∈ T.2, b = 0 ∨ IsUnit b := fun b hb =>
      hu b ((Finset.mem_inter.mp (hT2 ▸ hb)).1)
    have hA' : T.1.Nonempty :=
      hA.mono (hT1.symm ▸ Finset.subset_union_left)
    have ih' := ih T.2.card (lt_of_lt_of_le hB'lt hBn) T.1 T.2 le_rfl hA' h0' hu'
    calc min k (A.card + B.card - 1)
        = min k (T.1.card + T.2.card - 1) := by rw [hTcard]
      _ ≤ (T.1 + T.2).card := ih'
      _ ≤ (A + B).card := Finset.card_mono hTsub
  · -- pas de (a0,b0) : A est periodique - contradiction avec cardinal
    push_neg at hfull
    by_cases hB1 : B.card ≤ 1
    · -- B = {0} : A + B = A
      have hBeq : B = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨h0, fun x hx =>
          Finset.card_le_one.mp hB1 x hx 0 h0⟩
      rw [hBeq]
      simp
    · -- B >= 2 : prendre b0 ≠ 0 unite → A + b0 = A → k | |A| → A = univ
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (by omega : 1 < B.card)
      obtain ⟨b0, hb0, hb0n⟩ : ∃ b0 ∈ B, b0 ≠ 0 := by
        rcases eq_or_ne x 0 with hx0 | hx0
        · exact ⟨y, hy, fun h => hxy (hx0.trans h.symm)⟩
        · exact ⟨x, hx, hx0⟩
      have hAbs : A.image (· + b0) ⊆ A := by
        intro x hx
        rw [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
        exact hfull a ha b0 hb0 hb0n
      have hinj : Set.InjOn (· + b0) A :=
        Set.injOn_of_injective (fun x y h => add_right_cancel h)
      have heq : A.image (· + b0) = A :=
        Finset.eq_of_subset_of_card_le hAbs
          (by rw [Finset.card_image_of_injOn hinj])
      have hsum : ∑ x ∈ A, x = ∑ a ∈ A, (a + b0) := by
        have h := Finset.sum_image (s := A) (g := (· + b0)) (f := id) hinj
        rw [heq] at h; simpa using h
      rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
      have h0b : A.card • b0 = 0 :=
        add_left_cancel (show ∑ x ∈ A, x + A.card • b0 = ∑ x ∈ A, x + 0
          from by rw [add_zero]; exact hsum.symm)
      rw [nsmul_eq_mul] at h0b
      have hu' := hu b0 hb0
      rcases hu' with hb0z | hb0u
      · exact absurd hb0z hb0n
      have hA0 : (A.card : ZMod k) = 0 :=
        (IsUnit.mul_left_eq_zero hb0u).mp h0b
      have hkdvd : k ∣ A.card :=
        (CharP.cast_eq_zero_iff (ZMod k) k A.card).mp hA0
      have hAcard : A.card = k := by
        have hpos : 0 < A.card := Finset.card_pos.mpr hA
        have hle : A.card ≤ k := by
          have := Finset.card_le_univ A
          rwa [ZMod.card] at this
        have hkle : k ≤ A.card := Nat.le_of_dvd hpos hkdvd
        omega
      have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by
        rw [hAcard, ZMod.card])
      have : (A + B).card = k := by
        have hu2 : (A + B) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro x
          rw [hAuniv]
          exact Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0, h0, add_zero x⟩
        rw [hu2, Finset.card_univ, ZMod.card]
      omega

/-- La fibre : H = somme_e (1 + u_e) . 10^e pour e < L,
    representee comme ofDigits de la liste des chiffres. -/
def fibre (u : ℕ → ℕ) (L : ℕ) : ℕ :=
  Nat.ofDigits 10 ((List.range L).map fun e => 1 + u e)

/-- Recurrence de la fibre : fibre u (L+1) = fibre u L +
    10^L . (1 + u L). -/
theorem fibre_succ (u : ℕ → ℕ) (L : ℕ) :
    fibre u (L + 1) = fibre u L + 10 ^ L * (1 + u L) := by
  rw [fibre, List.range_succ, List.map_append, List.map_singleton,
      Nat.ofDigits_append]
  simp [fibre]

/-- Valeur de la fibre : somme_e (1 + u_e) . 10^e. -/
theorem fibre_val (u : ℕ → ℕ) (L : ℕ) :
    fibre u L = ∑ e ∈ Finset.range L, (1 + u e) * 10 ^ e := by
  induction' L with L ih
  · simp [fibre]
  · rw [fibre_succ, ih, Finset.sum_range_succ]
    ring

/-- Delta de la fibre : v = u + D (sur Z) change la valeur
    de somme_e D_e . 10^e. -/
theorem fibre_delta (u v : ℕ → ℕ) (D : ℕ → ℤ) (L : ℕ)
    (hd : ∀ e, (v e : ℤ) = u e + D e) :
    (fibre v L : ℤ) = (fibre u L : ℤ) +
      ∑ e ∈ Finset.range L, D e * (10 : ℤ) ^ e := by
  rw [fibre_val u, fibre_val v]; push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [hd e]; ring

/-- Echange applique a la fibre : modifier u aux positions
    3i, 3i+1, 3i+2 par des deltas entiers d de somme nulle
    change la valeur de 9.10^{3i}.(d1 + 11.d2) (sur Z). -/
theorem fibre_exchange_delta (u v : ℕ → ℕ) (d : ℕ → ℤ) (L i : ℕ)
    (h3i : 3 * i + 2 < L)
    (hd : ∀ e, (v e : ℤ) = u e + d e)
    (hd0 : ∀ e, e ∉ ({3 * i, 3 * i + 1, 3 * i + 2} : Finset ℕ) → d e = 0)
    (hbal : d (3 * i) + d (3 * i + 1) + d (3 * i + 2) = 0) :
    (fibre v L : ℤ) = fibre u L +
      9 * 10 ^ (3 * i) * (d (3 * i + 1) + 11 * d (3 * i + 2)) := by
  rw [fibre_delta u v d L hd]; congr 1
  have hset : ({3 * i, 3 * i + 1, 3 * i + 2} : Finset ℕ) ⊆
      Finset.range L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      rw [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hset (fun e _ he => by
    have hde : d e = 0 := hd0 e he
    rw [hde]; simp)]
  have hi1 : 3 * i ∉ ({3 * i + 1, 3 * i + 2} : Finset ℕ) := by
    simp
  have hi2 : 3 * i + 1 ∉ ({3 * i + 2} : Finset ℕ) := by
    simp
  rw [Finset.sum_insert hi1, Finset.sum_insert hi2,
      Finset.sum_singleton]
  have h0d : d (3 * i) = -(d (3 * i + 1) + d (3 * i + 2)) := by
    omega
  have e1 : (10 : ℤ) ^ (3 * i + 1) = 10 * 10 ^ (3 * i) :=
    pow_succ' 10 (3 * i)
  have e2 : (10 : ℤ) ^ (3 * i + 2) = 10 * 10 ^ (3 * i + 1) :=
    pow_succ' 10 (3 * i + 1)
  rw [h0d, e1, e2]; ring

/-- Deltas equilibres sur s triplets disjoints {3j+3,3j+4,
    3j+5} (j < s) : la fibre change de la somme des
    9.10^{3(j+1)}.(D(3j+4) + 11 D(3j+5)). -/
theorem fibre_stages_delta (u v : ℕ → ℕ) (D : ℕ → ℤ) (L s : ℕ)
    (hL : 3 * s + 3 ≤ L)
    (hd : ∀ e, (v e : ℤ) = u e + D e)
    (hT : ∀ e, e ∉ (Finset.range s).biUnion
        (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) → D e = 0)
    (hbal : ∀ j < s,
        D (3*j+3) + D (3*j+4) + D (3*j+5) = 0) :
    (fibre v L : ℤ) = (fibre u L : ℤ) + ∑ j ∈ Finset.range s,
      9 * 10 ^ (3*(j+1)) * (D (3*j+4) + 11 * D (3*j+5)) := by
  rw [fibre_delta u v D L hd]; congr 1
  have hsub : (Finset.range s).biUnion
      (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) ⊆
      Finset.range L := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxt⟩ := hx
    rw [Finset.mem_range] at hj ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl <;> omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range s) : Set ℕ)
      (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) := by
    intro j _ j' _ hjj'
    rw [Function.onFun]
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with h | h | h <;> omega
  rw [← Finset.sum_subset hsub (fun e _ he => by
    have hde : D e = 0 := hT e he
    rw [hde]; simp)]
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hi1 : 3*j+3 ∉ ({3*j+4, 3*j+5} : Finset ℕ) := by simp
  have hi2 : 3*j+4 ∉ ({3*j+5} : Finset ℕ) := by simp
  rw [Finset.sum_insert hi1, Finset.sum_insert hi2,
      Finset.sum_singleton]
  have h0 : D (3*j+3) = -(D (3*j+4) + D (3*j+5)) := by
    have := hbal j hj; omega
  have e1 : (10 : ℤ) ^ (3*j+4) = 10 * 10 ^ (3*j+3) :=
    pow_succ' 10 (3*j+3)
  have e2 : (10 : ℤ) ^ (3*j+5) = 10 * 10 ^ (3*j+4) :=
    pow_succ' 10 (3*j+4)
  have e3 : 3*(j+1) = 3*j+3 := by ring
  rw [h0, e2, e1, e3]; ring

/-- Les chiffres de la fibre sont exactement les 1 + u_e
    (des que u_e <= 8). -/
theorem fibre_digits (u : ℕ → ℕ) (L : ℕ) (hu : ∀ e < L, u e ≤ 8) :
    Nat.digits 10 (fibre u L) = (List.range L).map fun e => 1 + u e := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro d hd
    rw [List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have := hu e (List.mem_range.mp he)
    omega
  · intro hne
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with rfl | h
      · simp at hne
      · exact h
    have : ((List.range L).map fun e => 1 + u e).getLast hne
        = 1 + u (L - 1) := by
      simp [List.getLast_map, List.getLast_range (by simpa using hL.ne')]
    rw [this]; omega

/-- sigma(H) = L + somme u_e ; en particulier = L + K si
    somme u_e = K. -/
theorem fibre_sigma (u : ℕ → ℕ) (L : ℕ) (hu : ∀ e < L, u e ≤ 8) :
    sigma10 (fibre u L) = L + ((List.range L).map u).sum := by
  rw [sigma10, fibre_digits u L hu]
  have hgen : ∀ l : List ℕ,
      ((l.map fun e => 1 + u e).sum) = l.length + (l.map u).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.length_cons, ih]; omega
  rw [hgen, List.length_range]

/-- Alignement : g = gcd(9,m) divise toujours n des que m | n
    (la condition g | sigma_total est donc automatique
    puisque sigma_total = n). -/
theorem align_trivial (g m n : ℕ) (hgm : g = Nat.gcd 9 m) (hmn : m ∣ n) :
    g ∣ n :=
  Nat.dvd_trans (hgm ▸ Nat.gcd_dvd_right 9 m) hmn

/-- Assemblage final : si B et H sont a chiffres non nuls,
    B /= 0, et n divise B + 10^{len B}.H, alors N = B + 10^d.H
    est un temoin de l existence (somme sigma B + sigma H,
    au moins 2 chiffres des que len B + len H >= 2). -/
theorem assemble (n B H : ℕ) (hB : B ≠ 0)
    (hnonB : allNonzero B) (hnonH : allNonzero H)
    (hdiv : n ∣ B + 10 ^ (Nat.digits 10 B).length * H)
    (hsum : sigma10 B + sigma10 H = n)
    (hlen : 2 ≤ (Nat.digits 10 B).length + (Nat.digits 10 H).length) :
    ∃ N : ℕ, n ∣ N ∧ allNonzero N ∧ sigma10 N = n ∧
        (Nat.digits 10 N).length ≥ 2 := by
  refine ⟨B + 10 ^ (Nat.digits 10 B).length * H, hdiv, ?_, ?_, ?_⟩
  · rw [nonzero_concat B H hB, hnonB, hnonH]; rfl
  · rw [sigma_concat B H hB]; exact hsum
  · rw [digits_concat B H hB, List.length_append]; exact hlen

/-- Division coprime : si R et m copremiers divisent N,
    alors R.m | N. -/
theorem coprime_mul_dvd {R m N : ℕ} (hcop : Nat.Coprime R m)
    (hR : R ∣ N) (hm : m ∣ N) : R * m ∣ N :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hR hm

/-- Reduction mod R : si R | 10^d et R | B, alors
    R | B + 10^d.H (le bloc bas absorbe la fibre). -/
theorem dvd_concat_base (R B H d : ℕ) (hR10 : R ∣ 10 ^ d)
    (hRB : R ∣ B) : R ∣ B + 10 ^ d * H :=
  dvd_add hRB (dvd_mul_of_dvd_left hR10 H)

/- DETTE CENTRALE (papier SS4-SS6) : pour m coprime a 10, tout
    residu t est atteint par une fibre a L positions et somme
    4L + r0 des que L >= 3s+4, s = ceil((M-1)/(U-1)) avec
    U in {16,28} (s <= m/27+1 dans le pire cas 3∤M).
    Contenu : grille d echange X (60 valeurs, echange
    9.10^{3i}(d1+11d2)), sous-ensembles d unites garanties. -/

/-- Le scalaire 9/g est premier avec M = m/g (g = gcd(9,m)) :
    c'est ce qui rend chaque facteur d'etage une unite mod M. -/
theorem scalar_unit (m : ℕ) :
    Nat.Coprime (9 / Nat.gcd 9 m) (m / Nat.gcd 9 m) :=
  Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left m (by norm_num))

/-- L'ensemble d'etage B* i dans ZMod M : {0} union
    {(9/g).10^{3i}.x mod M} pour x dans la liste d'unites. -/
def stageSet (M i g : ℕ) (xs : List ℤ) : Finset (ZMod M) :=
  {0} ∪ (xs.toFinset.image fun (x : ℤ) =>
    ((9 / g : ℕ) * 10 ^ (3 * i) : ZMod M) * (x : ZMod M))

theorem zero_mem_stageSet (M i g : ℕ) (xs : List ℤ) :
    (0 : ZMod M) ∈ stageSet M i g xs :=
  Finset.mem_union_left _ (Finset.mem_singleton_self 0)

/-- Les elements non nuls d'un etage sont des unites, des que
    9/g, 10 et chaque x de la liste sont des unites mod M. -/
theorem stageSet_units (M i g : ℕ) (xs : List ℤ)
    (hsc : IsUnit ((9 / g : ℕ) : ZMod M))
    (h10 : IsUnit ((10 : ℕ) : ZMod M))
    (hx : ∀ x ∈ xs, IsUnit (x : ZMod M)) :
    ∀ b ∈ stageSet M i g xs, b = 0 ∨ IsUnit b := by
  intro b hb
  rw [stageSet, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image] at hb
  rcases hb with rfl | ⟨x, hxs, rfl⟩
  · exact Or.inl rfl
  · right
    exact ((hsc.mul (h10.pow _)).mul (hx x (List.mem_toFinset.mp hxs)))

/-- Cardinal d'un etage : pour M > 184, les x distincts
    donnent des residus distincts (l'injectivite vient du cast
    et de la multiplication par l'unite), et 0 n'est pas
    atteint, donc |B*_i| = |xs| + 1. -/
theorem stageSet_card (M i g : ℕ) (xs : List ℤ)
    (hM : 184 < M) (hsc : IsUnit ((9 / g : ℕ) * 10 ^ (3 * i) : ZMod M))
    (hnd : xs.Nodup) (hxb : ∀ x ∈ xs, |x| ≤ 92)
    (hx0 : ∀ x ∈ xs, x ≠ 0) :
    (stageSet M i g xs).card = xs.length + 1 := by
  have hc0 : ∀ x ∈ xs, (x : ZMod M) ≠ 0 := by
    intro x hx hxe
    rw [CharP.intCast_eq_zero_iff (ZMod M) M] at hxe
    have h2 : M ∣ x.natAbs := Int.natCast_dvd.mp hxe
    have h3 : x.natAbs ≤ 92 := by
      have h := hxb x hx
      rw [← Int.natCast_natAbs x] at h
      exact_mod_cast h
    have h4 : x.natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt h2 (by omega)
    exact hx0 x hx (Int.natAbs_eq_zero.mp h4)
  have hinj : Set.InjOn (fun (x : ℤ) =>
      ((9 / g : ℕ) * 10 ^ (3 * i) : ZMod M) * (x : ZMod M))
      (↑xs.toFinset : Set ℤ) := by
    intro x hx y hy hxy
    have hxy' : (x : ZMod M) = (y : ZMod M) :=
      hsc.mul_right_inj.mp hxy
    rw [Finset.mem_coe, List.mem_toFinset] at hx hy
    rw [ZMod.intCast_eq_intCast_iff] at hxy'
    have hdvd : (M : ℤ) ∣ (y - x) := Int.modEq_iff_dvd.mp hxy'
    have h2 : M ∣ (y - x).natAbs := Int.natCast_dvd.mp hdvd
    have hlt : (y - x).natAbs < M := by
      have h1 := hxb x hx; have h2' := hxb y hy
      have hb : |y - x| ≤ (184 : ℤ) := by
        have hx' := abs_le.mp h1
        have hy' := abs_le.mp h2'
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hlt' : (|y - x| : ℤ) < M :=
        lt_of_le_of_lt hb (by exact_mod_cast hM)
      rw [← Int.natCast_natAbs] at hlt'
      exact_mod_cast hlt'
    have h0 : (y - x).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h2 hlt
    exact (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)).symm
  have h0im : (0 : ZMod M) ∉ xs.toFinset.image fun (x : ℤ) =>
      ((9 / g : ℕ) * 10 ^ (3 * i) : ZMod M) * (x : ZMod M) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨x, hx, hxe⟩ := h
    have hx' : x ∈ xs := List.mem_toFinset.mp hx
    have : (x : ZMod M) = 0 := hsc.mul_right_eq_zero.mp hxe
    exact hc0 x hx' this
  rw [stageSet, Finset.singleton_union,
      Finset.card_insert_of_notMem h0im,
      Finset.card_image_of_injOn hinj,
      List.toFinset_card_of_nodup hnd]

/-- Tout element de la liste 16 ({2,5}-smooth) a sa valeur
    absolue divisant 160 ; pour M coprime a 10 c'est donc une
    unite mod M. -/
theorem xunit25 (M : ℕ) (hM : Nat.Coprime M 10) :
    ∀ x ∈ Xsmooth25, IsUnit (x : ZMod M) := by
  have h160 : (160 : ℕ).Coprime M := by
    have h10 : (10 : ℕ).Coprime M := Nat.coprime_comm.mp hM
    have h2 : (2 : ℕ).Coprime M := h10.coprime_dvd_left (by norm_num)
    have h5 : (5 : ℕ).Coprime M := h10.coprime_dvd_left (by norm_num)
    have h25 : (2 ^ 5 : ℕ).Coprime M :=
      (Nat.coprime_pow_left_iff (show 0 < 5 by norm_num) 2 M).mpr h2
    rw [show (160 : ℕ) = 2 ^ 5 * 5 by norm_num]
    exact (Nat.coprime_mul_iff_left).mpr ⟨h25, h5⟩
  intro x hx
  have hxd : x.natAbs ∣ 160 := by fin_cases hx <;> decide
  have hxu : IsUnit ((x.natAbs : ℕ) : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    exact h160.coprime_dvd_left hxd
  rcases Int.natAbs_eq x with h | h
  · rw [h, Int.cast_natCast]; exact hxu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hxu.neg

/-- Tout element de la liste 28 ({2,3,5}-smooth) a sa valeur
    absolue divisant 2880 ; pour M coprime a 30 c'est une
    unite mod M. -/
theorem xunit235 (M : ℕ) (hM : Nat.Coprime M 30) :
    ∀ x ∈ Xsmooth235, IsUnit (x : ZMod M) := by
  have h2880 : (2880 : ℕ).Coprime M := by
    have h30 : (30 : ℕ).Coprime M := Nat.coprime_comm.mp hM
    have h2 : (2 : ℕ).Coprime M := h30.coprime_dvd_left (by norm_num)
    have h3 : (3 : ℕ).Coprime M := h30.coprime_dvd_left (by norm_num)
    have h5 : (5 : ℕ).Coprime M := h30.coprime_dvd_left (by norm_num)
    have h26 : (2 ^ 6 : ℕ).Coprime M :=
      (Nat.coprime_pow_left_iff (show 0 < 6 by norm_num) 2 M).mpr h2
    have h32 : (3 ^ 2 : ℕ).Coprime M :=
      (Nat.coprime_pow_left_iff (show 0 < 2 by norm_num) 3 M).mpr h3
    rw [show (2880 : ℕ) = 2 ^ 6 * 3 ^ 2 * 5 by norm_num]
    exact (Nat.coprime_mul_iff_left).mpr
      ⟨(Nat.coprime_mul_iff_left).mpr ⟨h26, h32⟩, h5⟩
  intro x hx
  have hxd : x.natAbs ∣ 2880 := by fin_cases hx <;> decide
  have hxu : IsUnit ((x.natAbs : ℕ) : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    exact h2880.coprime_dvd_left hxd
  rcases Int.natAbs_eq x with h | h
  · rw [h, Int.cast_natCast]; exact hxu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hxu.neg

/-- Appartenance a une somme d'etages : x in sum_j B j ssi il
    existe des choix f j in B j dont x est la somme. -/
theorem mem_sum_range {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (B : ℕ → Finset α) (x : α) :
    ∀ s : ℕ, x ∈ ∑ j ∈ Finset.range s, B j ↔
      ∃ f : ℕ → α, (∀ j < s, f j ∈ B j) ∧
        x = ∑ j ∈ Finset.range s, f j := by
  intro s
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih a).mp ha
      refine ⟨Function.update f s b, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j s with h | h
        · rw [Function.update_of_ne (Nat.ne_of_lt h)]
          exact hf j h
        · have hjs : j = s := by omega
          subst hjs
          rw [Function.update_self]
          exact hb
      · rw [Finset.sum_range_succ, Function.update_self]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (by
          rw [Finset.mem_range] at hj; omega)]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ j ∈ Finset.range s, f j, ?_, f s, hf s (by simp),
        by rw [Finset.sum_range_succ]⟩
      exact (ih _).mpr ⟨f, fun j hj => hf j (by omega), rfl⟩

/-- Inversion de la grille : x in Xgrid ssi x = d1 + 11.d2
    avec (d1,d2) in [-4,4]^2, |d1+d2| <= 4, x /= 0.
    Le d0 equilibrant est alors -(d1+d2) in [-4,4]. -/
theorem mem_XR_iff (d : ℤ) :
    d ∈ ((List.range 9).map fun (i : ℕ) => (i : ℤ) - 4) ↔
      -4 ≤ d ∧ d ≤ 4 := by
  constructor
  · intro h
    fin_cases h <;> decide
  · intro ⟨h1, h2⟩
    interval_cases d <;> decide

theorem Xgrid_mem_iff (x : ℤ) :
    x ∈ Xgrid ↔ ∃ d1 d2 : ℤ, -4 ≤ d1 ∧ d1 ≤ 4 ∧ -4 ≤ d2 ∧
      d2 ≤ 4 ∧ -4 ≤ d1 + d2 ∧ d1 + d2 ≤ 4 ∧
      x = d1 + 11 * d2 ∧ x ≠ 0 := by
  constructor
  · intro hx
    unfold Xgrid at hx
    rw [List.mem_filterMap] at hx
    obtain ⟨⟨d1, d2⟩, hp, hopt⟩ := hx
    dsimp only at hopt
    replace hp : (d1, d2) ∈
        ((List.range 9).map fun i => (i : ℤ) - 4) ×ˢ
        ((List.range 9).map fun i => (i : ℤ) - 4) := hp
    rw [List.mem_product] at hp
    replace hp : d1 ∈
        (List.range 9).map (fun i : ℕ => (i : ℤ) - 4) ∧
        d2 ∈ (List.range 9).map (fun i : ℕ => (i : ℤ) - 4) := hp
    rw [mem_XR_iff, mem_XR_iff] at hp
    split at hopt
    · next hc =>
      obtain ⟨h1, h2, h3⟩ := hc
      injection hopt with hopt
      exact ⟨d1, d2, hp.1.1, hp.1.2, hp.2.1, hp.2.2, h1, h2,
        hopt.symm, hopt ▸ h3⟩
    · contradiction
  · rintro ⟨d1, d2, hd1a, hd1b, hd2a, hd2b, h1, h2, rfl, h3⟩
    unfold Xgrid
    rw [List.mem_filterMap]
    refine ⟨⟨d1, d2⟩, ?_, ?_⟩
    · show (d1, d2) ∈
        ((List.range 9).map fun i => (i : ℤ) - 4) ×ˢ
        ((List.range 9).map fun i => (i : ℤ) - 4)
      rw [List.mem_product]
      show d1 ∈ (List.range 9).map (fun i : ℕ => (i : ℤ) - 4) ∧
        d2 ∈ (List.range 9).map (fun i : ℕ => (i : ℤ) - 4)
      rw [mem_XR_iff, mem_XR_iff]
      exact ⟨⟨hd1a, hd1b⟩, ⟨hd2a, hd2b⟩⟩
    · dsimp only
      rw [if_pos ⟨h1, h2, h3⟩]

theorem zero_mem_sum_range {α : Type*} [AddCommMonoid α]
    [DecidableEq α] (s : ℕ) (B : ℕ → Finset α)
    (h0 : ∀ j, (0 : α) ∈ B j) :
    (0 : α) ∈ ∑ j ∈ Finset.range s, B j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    simpa using Finset.add_mem_add ih (h0 s)

/-- Iteration de Chowla : si chaque B_j contient 0, que tout
    element non nul de B_j est une unite, et que |B_j| >= q+1,
    alors la somme des s premiers etages a cardinal >=
    min(k, s*q+1) (k = card de l'anneau). -/
theorem sumset_stages (k q : ℕ) [NeZero k]
    (B : ℕ → Finset (ZMod k)) (h0 : ∀ j, (0 : ZMod k) ∈ B j)
    (hu : ∀ j, ∀ x ∈ B j, x ≠ 0 → IsUnit x)
    (hq : ∀ j, q + 1 ≤ (B j).card) (s : ℕ) :
    min k (s * q + 1) ≤
      (∑ j ∈ Finset.range s, B j).card := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hle : (∑ j ∈ Finset.range s, B j).card ≤
        ((∑ j ∈ Finset.range s, B j) + B s).card := by
      apply Finset.card_le_card
      intro x hx
      have hx' : x = x + (0 : ZMod k) := (add_zero x).symm
      rw [hx']
      exact Finset.add_mem_add hx (h0 s)
    have hchow := chowla k (∑ j ∈ Finset.range s, B j) (B s)
      ⟨(0 : ZMod k), zero_mem_sum_range _ _ h0⟩ (h0 s)
      (fun x hx => (eq_or_ne x 0).elim Or.inl
        (fun hne => Or.inr (hu s x hx hne)))
    have hcard : min k ((∑ j ∈ Finset.range s, B j).card +
        (B s).card - 1) ≤
        ((∑ j ∈ Finset.range s, B j) + B s).card := hchow
    rcases lt_or_ge (s * q + 1) k with hkc | hkc
    · have hSk : s * q + 1 ≤
          (∑ j ∈ Finset.range s, B j).card := by
        rwa [min_eq_right (le_of_lt hkc)] at ih
      calc min k ((s + 1) * q + 1)
          ≤ min k ((∑ j ∈ Finset.range s, B j).card +
              (B s).card - 1) := by
            apply min_le_min_left k
            have hB : q + 1 ≤ (B s).card := hq s
            have h0S : 0 < (∑ j ∈ Finset.range s, B j).card :=
              Finset.card_pos.mpr
                ⟨(0 : ZMod k), zero_mem_sum_range _ _ h0⟩
            rw [show (s + 1) * q + 1 = s * q + q + 1 from by ring]
            omega
        _ ≤ ((∑ j ∈ Finset.range s, B j) + B s).card := hcard
    · -- la somme partielle atteint deja l'univers
      have hSk : k ≤ (∑ j ∈ Finset.range s, B j).card := by
        rwa [min_eq_left hkc] at ih
      have huniv : (∑ j ∈ Finset.range s, B j) =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [ZMod.card]
        refine le_antisymm ?_ hSk
        have h := Finset.card_le_univ
          (∑ j ∈ Finset.range s, B j)
        rwa [ZMod.card] at h
      have hsub : (Finset.univ : Finset (ZMod k)) ⊆
          (∑ j ∈ Finset.range s, B j) + B s := by
        rw [← huniv]
        intro x hx
        simpa using Finset.add_mem_add hx (h0 s)
      calc min k ((s + 1) * q + 1) ≤ k := min_le_left _ _
        _ = (Finset.univ : Finset (ZMod k)).card := by
            rw [Finset.card_univ, ZMod.card]
        _ ≤ ((∑ j ∈ Finset.range s, B j) + B s).card :=
            Finset.card_le_card hsub

/-- Couverture par les etages : si chaque etage a >= q+1
    elements (0 inclus) et s.q >= M-1, la somme des s etages
    est tout ZMod M. C'est sumset_stages applique aux B*_j. -/
theorem stage_cover (M g q s : ℕ) [NeZero M] (xs : List ℤ)
    (hM : 184 < M)
    (hsc : IsUnit ((9 / g : ℕ) : ZMod M))
    (h10 : IsUnit ((10 : ℕ) : ZMod M))
    (hxu : ∀ x ∈ xs, IsUnit (x : ZMod M))
    (hnd : xs.Nodup) (hxb : ∀ x ∈ xs, |x| ≤ 92)
    (hx0 : ∀ x ∈ xs, x ≠ 0)
    (hq : q ≤ xs.length) (hs : M ≤ s * q + 1) :
    ∑ j ∈ Finset.range s, stageSet M (j + 1) g xs = Finset.univ := by
  have hcard : ∀ j, (stageSet M (j + 1) g xs).card =
      xs.length + 1 := by
    intro j
    apply stageSet_card M (j + 1) g xs hM _ hnd hxb hx0
    push_cast
    exact hsc.mul (h10.pow _)
  have hsum := sumset_stages M q
    (fun j => stageSet M (j + 1) g xs)
    (fun j => zero_mem_stageSet _ _ _ _)
    (fun j x hx hx0 =>
      (stageSet_units _ _ _ _ hsc h10 hxu x hx).resolve_left hx0)
    (fun j => by rw [hcard j]; omega)
    s
  rw [min_eq_left hs] at hsum
  have hle2 : (∑ j ∈ Finset.range s, stageSet M (j + 1) g xs).card
      ≤ M := by
    have h := Finset.card_le_univ
      (∑ j ∈ Finset.range s, stageSet M (j + 1) g xs)
    rwa [ZMod.card] at h
  have hfc : Fintype.card (ZMod M) = M := ZMod.card M
  exact Finset.eq_univ_of_card _ (by omega)

/- La cible de couverture : pour L assez grand, tout residu t
    dans le coset compatible (t ≡ L+K mod g) est atteint par une
    fibre de longueur L et somme L+K - c'est-a-dire par une
    fonction u avec u_e <= 8 et somme K = 4L+r0. La preuve
    assemble : dichotomie 3|M (16 unites) / 3 non|M (28 unites),
    couverture par sumset_stages, machine M<=600, alignement
    du coset (g | 9 automatique car g | n), traduction du
    residu en la fonction u. -/

/-- Fonction de base des fibres : u = 4 partout, plus 1 sur r0
    positions libres - les positions 0,1,2 tant que e < r0, et
    3s+3 quand r0 = 4. Les triplets d'echange {3j+3,3j+4,3j+5},
    j < s, ne rencontrent jamais ces positions libres. -/
def ubase (s r0 : ℕ) (e : ℕ) : ℕ :=
  if (e < 3 ∧ e < r0) ∨ (e = 3 * s + 3 ∧ r0 = 4) then 5 else 4

theorem ubase_le (s r0 : ℕ) (hr0 : r0 ≤ 4) (e : ℕ) :
    ubase s r0 e ≤ 8 := by
  rw [ubase]; split_ifs <;> omega

/-- Les triplets d'echange portent la valeur de base 4 :
    indispensable pour que les offsets d in [-4,4] gardent
    u dans [0,8]. -/
theorem ubase_triple (s r0 : ℕ) (j e : ℕ) (hj : j < s)
    (he : e ∈ ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) :
    ubase s r0 e = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rw [ubase, if_neg]
  push_neg
  refine ⟨by omega, fun h => ?_⟩
  rcases he with rfl | rfl | rfl <;> omega

/-- Hors du support (positions >= 3s+4), ubase vaut 4. -/
theorem ubase_out (s r0 e : ℕ) (he : 3 * s + 4 ≤ e) :
    ubase s r0 e = 4 := by
  rw [ubase, if_neg]; push_neg
  refine ⟨by omega, fun h => by omega⟩

private theorem indicator_at_successor (L p : ℕ) (P : Prop) [Decidable P] :
    (if p < L+1 ∧ P then 1 else 0 : ℕ) =
      (if p < L ∧ P then 1 else 0) + (if L = p ∧ P then 1 else 0) := by
  by_cases h : P
  · simp only [h, and_true]
    split_ifs <;> omega
  · simp [h]

private theorem ubase_as_indicators (s r0 e : ℕ) :
    ubase s r0 e = 4 +
      (if e = 0 ∧ 0 < r0 then 1 else 0) +
      (if e = 1 ∧ 1 < r0 then 1 else 0) +
      (if e = 2 ∧ 2 < r0 then 1 else 0) +
      (if e = 3*s+3 ∧ r0 = 4 then 1 else 0) := by
  by_cases hs : e = 3*s+3
  · subst e
    have he : ¬3*s+3<3 := by omega
    have h0 : 3*s+3 ≠ 0 := by omega
    have h1 : 3*s+3 ≠ 1 := by omega
    have h2 : 3*s+3 ≠ 2 := by omega
    simp only [ubase, he, h0, h1, h2, false_and, true_and, false_or, if_false, add_zero]
    split_ifs <;> omega
  by_cases he : e < 3
  · interval_cases e <;> simp [ubase] <;> split_ifs <;> omega
  · have h0 : e ≠ 0 := by omega
    have h1 : e ≠ 1 := by omega
    have h2 : e ≠ 2 := by omega
    simp [ubase, hs, he, h0, h1, h2]

theorem ubase_sum_aux (s r0 L : ℕ) :
    ((List.range L).map (ubase s r0)).sum = 4 * L +
      (if 0 < L ∧ 0 < r0 then 1 else 0) +
      (if 1 < L ∧ 1 < r0 then 1 else 0) +
      (if 2 < L ∧ 2 < r0 then 1 else 0) +
      (if 3 * s + 3 < L ∧ r0 = 4 then 1 else 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih, ubase_as_indicators]
    rw [indicator_at_successor L 0, indicator_at_successor L 1,
      indicator_at_successor L 2, indicator_at_successor L (3*s+3)]
    omega

/-- Somme de la base : Σ_{e<L} ubase e = 4L + r0 des que la
    position libre haute 3s+3 est dans la fibre (L >= 3s+4). -/
theorem ubase_sum (s r0 L : ℕ) (hr0 : r0 ≤ 4)
    (hL : 3 * s + 4 ≤ L) :
    ((List.range L).map (ubase s r0)).sum = 4 * L + r0 := by
  rw [ubase_sum_aux]
  split_ifs <;> omega

/-- Somme des deltas portes par les s triplets equilibres :
    elle est nulle (chaque triplet somme a 0). -/
theorem sum_stages_zero (D : ℕ → ℤ) (L s : ℕ)
    (hL : 3 * s + 3 ≤ L)
    (hT : ∀ e, e ∉ (Finset.range s).biUnion
        (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) → D e = 0)
    (hbal : ∀ j < s,
        D (3*j+3) + D (3*j+4) + D (3*j+5) = 0) :
    ∑ e ∈ Finset.range L, D e = 0 := by
  have hsub : (Finset.range s).biUnion
      (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) ⊆
      Finset.range L := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxt⟩ := hx
    rw [Finset.mem_range] at hj ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub (fun e _ he => by
    have hde : D e = 0 := hT e he
    rw [hde])]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range s) : Set ℕ)
      (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) := by
    intro j _ j' _ hjj'
    rw [Function.onFun]
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with h | h | h <;> omega
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have hi1 : 3*j+3 ∉ ({3*j+4, 3*j+5} : Finset ℕ) := by simp
  have hi2 : 3*j+4 ∉ ({3*j+5} : Finset ℕ) := by simp
  rw [Finset.sum_insert hi1, Finset.sum_insert hi2,
      Finset.sum_singleton]
  have := hbal j hj; omega

/-- Assemblage de la fonction u a partir d'une suite de
    valeurs de grille x_j (delta d'etage = 9.10^{3(j+1)}.x_j) :
    chaque x_j se decompose en d1 + 11.d2 (grille) ou vaut 0,
    on pose D(3j+3) = -(d1+d2), D(3j+4) = d1, D(3j+5) = d2,
    et u = ubase + D. Alors u in [0,8], somme 4L+r0, et la
    fibre bouge de la somme des deltas d'etage. -/
theorem build_u (s r0 L : ℕ) (hs : 3 * s + 4 ≤ L) (hr0 : r0 ≤ 4)
    (x : ℕ → ℤ)
    (hx : ∀ j < s, (x j = 0) ∨ ∃ d1 d2 : ℤ,
      -4 ≤ d1 ∧ d1 ≤ 4 ∧ -4 ≤ d2 ∧ d2 ≤ 4 ∧
      -4 ≤ d1 + d2 ∧ d1 + d2 ≤ 4 ∧ x j = d1 + 11 * d2) :
    ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
      ((List.range L).map u).sum = 4 * L + r0 ∧
      ((fibre u L : ℤ) = (fibre (ubase s r0) L : ℤ) +
        ∑ j ∈ Finset.range s,
          9 * 10 ^ (3 * (j + 1)) * x j) := by
  classical
  -- decomposition de grille par choix, (0,0) si x j = 0
  have hdx : ∀ j < s, ∃ d1 d2 : ℤ,
      -4 ≤ d1 ∧ d1 ≤ 4 ∧ -4 ≤ d2 ∧ d2 ≤ 4 ∧
      -4 ≤ d1 + d2 ∧ d1 + d2 ≤ 4 ∧ x j = d1 + 11 * d2 := by
    intro j hj
    rcases hx j hj with h0 | h
    · exact ⟨0, 0, by omega, by omega, by omega, by omega,
        by omega, by omega, by rw [h0]; ring⟩
    · exact h
  choose! d1 d2 hd using hdx
  -- delta sur les triplets : position e = 3 + (3j + r), r<3
  let D : ℕ → ℤ := fun e =>
    if 3 ≤ e ∧ e < 3 * s + 3 then
      (let j := (e - 3) / 3
       let r := (e - 3) % 3
       if r = 0 then -(d1 j + d2 j)
       else if r = 1 then d1 j else d2 j)
    else 0
  have hDt : ∀ j < s, D (3*j+3) = -(d1 j + d2 j) ∧
      D (3*j+4) = d1 j ∧ D (3*j+5) = d2 j := by
    intro j hj
    have hc1 : 3 ≤ 3*j+3 ∧ 3*j+3 < 3*s+3 := ⟨by omega, by omega⟩
    have hc2 : 3 ≤ 3*j+4 ∧ 3*j+4 < 3*s+3 := ⟨by omega, by omega⟩
    have hc3 : 3 ≤ 3*j+5 ∧ 3*j+5 < 3*s+3 := ⟨by omega, by omega⟩
    have e1 : (3*j+3) - 3 = 3*j := by omega
    have e2 : (3*j+4) - 3 = 3*j+1 := by omega
    have e3 : (3*j+5) - 3 = 3*j+2 := by omega
    have q1 : (3*j+3-3)/3 = j := by rw [e1]; omega
    have q2 : (3*j+4-3)/3 = j := by rw [e2]; omega
    have q3 : (3*j+5-3)/3 = j := by rw [e3]; omega
    have r1 : (3*j+3-3)%3 = 0 := by rw [e1]; omega
    have r2 : (3*j+4-3)%3 = 1 := by rw [e2]; omega
    have r3 : (3*j+5-3)%3 = 2 := by rw [e3]; omega
    simp only [D]
    rw [if_pos hc1, if_pos hc2, if_pos hc3]
    simp only [q1, q2, q3, r1, r2, r3]
    norm_num
  have hT : ∀ e, e ∉ (Finset.range s).biUnion
      (fun j => ({3*j+3, 3*j+4, 3*j+5} : Finset ℕ)) →
      D e = 0 := by
    intro e he
    simp only [D]
    by_cases hcond : 3 ≤ e ∧ e < 3 * s + 3
    · exfalso
      apply he
      rw [Finset.mem_biUnion]
      refine ⟨(e - 3) / 3, ?_, ?_⟩
      · rw [Finset.mem_range]
        have := hcond.2
        omega
      · have h3 : e = 3 * ((e - 3) / 3) + 3 + (e - 3) % 3 := by
          have hdv := Nat.div_add_mod (e - 3) 3
          omega
        have hm : (e - 3) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : (e-3) % 3 = 0 ∨ (e-3) % 3 = 1 ∨
            (e-3) % 3 = 2) with hr | hr | hr
        · left; rw [hr] at h3; omega
        · right; left; rw [hr] at h3; omega
        · right; right; rw [hr] at h3; omega
    · rw [if_neg hcond]
  have hbal : ∀ j < s,
      D (3*j+3) + D (3*j+4) + D (3*j+5) = 0 := by
    intro j hj
    obtain ⟨e1, e2, e3⟩ := hDt j hj
    rw [e1, e2, e3]; ring
  -- u = ubase + D (positif : ubase = 4 sur les triplets)
  have hnn : ∀ e, 0 ≤ (ubase s r0 e : ℤ) + D e := by
    intro e
    by_cases hc : 3 ≤ e ∧ e < 3 * s + 3
    · have hj : (e - 3) / 3 < s := by omega
      have hub : ubase s r0 e = 4 := by
        apply ubase_triple s r0 ((e-3)/3) e hj
        have h3 : e = 3 * ((e - 3) / 3) + 3 + (e - 3) % 3 := by
          have hdv := Nat.div_add_mod (e - 3) 3
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : (e-3) % 3 = 0 ∨ (e-3) % 3 = 1 ∨
            (e-3) % 3 = 2) with hr | hr | hr
        · left; rw [hr] at h3; omega
        · right; left; rw [hr] at h3; omega
        · right; right; rw [hr] at h3; omega
      rw [hub]
      simp only [D]
      rw [if_pos hc]
      have hb := hd ((e-3)/3) hj
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
      by_cases hr0' : (e-3) % 3 = 0
      · rw [if_pos hr0']; omega
      · by_cases hr1' : (e-3) % 3 = 1
        · rw [if_neg hr0', if_pos hr1']; omega
        · rw [if_neg hr0', if_neg hr1']; omega
    · simp only [D]; rw [if_neg hc]
      have := ubase_le s r0 hr0 e; omega
  have hle8 : ∀ e < L,
      (Int.toNat ((ubase s r0 e : ℤ) + D e)) ≤ 8 := by
    intro e _
    by_cases hc : 3 ≤ e ∧ e < 3 * s + 3
    · have hj : (e - 3) / 3 < s := by omega
      have hub : ubase s r0 e = 4 := by
        apply ubase_triple s r0 ((e-3)/3) e hj
        have h3 : e = 3 * ((e - 3) / 3) + 3 + (e - 3) % 3 := by
          have hdv := Nat.div_add_mod (e - 3) 3
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : (e-3) % 3 = 0 ∨ (e-3) % 3 = 1 ∨
            (e-3) % 3 = 2) with hr | hr | hr
        · left; rw [hr] at h3; omega
        · right; left; rw [hr] at h3; omega
        · right; right; rw [hr] at h3; omega
      rw [hub]
      simp only [D]
      rw [if_pos hc]
      have hb := hd ((e-3)/3) hj
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
      rw [Int.toNat_le]
      by_cases hr0' : (e-3) % 3 = 0
      · rw [if_pos hr0']; omega
      · by_cases hr1' : (e-3) % 3 = 1
        · rw [if_neg hr0', if_pos hr1']; omega
        · rw [if_neg hr0', if_neg hr1']; omega
    · simp only [D]; rw [if_neg hc]
      rw [Int.toNat_le]
      have := ubase_le s r0 hr0 e; omega
  refine ⟨fun e => Int.toNat ((ubase s r0 e : ℤ) + D e),
    hle8, ?_, ?_⟩
  · -- somme : identique a ubase car Σ D = 0
    have hcast : ∀ e, ((Int.toNat
        ((ubase s r0 e : ℤ) + D e) : ℕ) : ℤ) =
        (ubase s r0 e : ℤ) + D e := fun e =>
      Int.toNat_of_nonneg (hnn e)
    have hsumD : ∑ e ∈ Finset.range L, D e = 0 :=
      sum_stages_zero D L s (by omega) hT hbal
    have hFE : ∀ (f : ℕ → ℕ) (n : ℕ),
        ((List.range n).map f).sum =
          ∑ e ∈ Finset.range n, f e := by
      intro f n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ih,
            Finset.sum_range_succ]
    rw [hFE, ← Nat.cast_inj (R := ℤ), Nat.cast_sum]
    calc ∑ e ∈ Finset.range L,
          ((Int.toNat ((ubase s r0 e : ℤ) + D e) : ℕ) : ℤ)
        = ∑ e ∈ Finset.range L, ((ubase s r0 e : ℤ) + D e) :=
          Finset.sum_congr rfl fun e _ => hcast e
      _ = (∑ e ∈ Finset.range L, (ubase s r0 e : ℤ)) + 0 := by
          rw [Finset.sum_add_distrib, hsumD]
      _ = ((4 * L + r0 : ℕ) : ℤ) := by
          rw [add_zero, ← Nat.cast_sum]
          congr 1
          rw [← hFE]
          exact ubase_sum s r0 L hr0 (by omega)
  · -- fibre : fibre_stages_delta
    have hd' : ∀ e, ((Int.toNat
        ((ubase s r0 e : ℤ) + D e) : ℕ) : ℤ) =
        ubase s r0 e + D e := fun e =>
      Int.toNat_of_nonneg (hnn e)
    have hf := fibre_stages_delta (ubase s r0)
      (fun e => Int.toNat ((ubase s r0 e : ℤ) + D e)) D L s
      (by omega) hd' hT hbal
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨e1, e2, e3⟩ := hDt j hj
    rw [e2, e3]
    have := hd j hj
    obtain ⟨-, -, -, -, -, -, hxeq⟩ := this
    rw [hxeq]

/-- g = gcd(9,m) est l'un de 1, 3, 9 (diviseur de 9 = 3^2). -/
theorem gcd9mem (m : ℕ) :
    Nat.gcd 9 m = 1 ∨ Nat.gcd 9 m = 3 ∨ Nat.gcd 9 m = 9 := by
  have h : Nat.gcd 9 m ∣ 9 := Nat.gcd_dvd_left 9 m
  obtain ⟨k, hk, hke⟩ :=
    (Nat.dvd_prime_pow Nat.prime_three).mp
      (show Nat.gcd 9 m ∣ 3 ^ 2 from h)
  rw [hke]
  interval_cases k <;> simp

/-! ## Pont bitmap -> Finset (certificats dans `A077754Cert`)

    `coverB_to_finset` relie le certificat bitmap `checkCoverB`
    (module `A077754Cert`, compile en processus frais pour le
    plafond memoire kernel) a l'enonce `Finset` utilise par
    `stage_cover_small{,'}`. -/

/-- `xres` = `emod` positif : `x % M ∈ [0, M)` donc `(x % M + M) % M = x % M`. -/
theorem xres_eq (M : Nat) (_hM : 0 < M) (x : Int) :
    xres M x = (x % (M : Int)).toNat := by
  unfold xres
  rw [Int.add_emod_right, Int.emod_emod]

/-- `xres` vu dans `ZMod M` coincide avec le cast `Int`. -/
theorem xres_cast (M : Nat) (hM : 0 < M) (x : Int) :
    ((xres M x : Nat) : ZMod M) = (x : ZMod M) := by
  have hnn : 0 ≤ x % (M : Int) :=
    Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hM))
  rw [xres_eq M hM x]
  rw [← Int.cast_natCast (R := ZMod M), Int.toNat_of_nonneg hnn]
  rw [ZMod.intCast_eq_intCast_iff]
  exact Int.mod_modEq _ _

/-- Forme deployee de `stageRes` (elimination du `let`). -/
theorem stageRes_def (M i g : Nat) (xs : List Int) :
    stageRes M i g xs
      = (xs.map fun x =>
          ((((9 / g) * 10 ^ (3 * i)) % M) * xres M x) % M).eraseDups :=
  rfl

/-- `stageRes` vue dans `ZMod M` = le morceau non nul de `stageSet`. -/
theorem stageRes_image (M i g : Nat) (hM : 0 < M) (xs : List Int) :
    ((stageRes M i g xs).toFinset.image fun (s : ℕ) => (s : ZMod M))
      = xs.toFinset.image (fun (x : Int) =>
          ((9 / g : Nat) * 10 ^ (3 * i) : ZMod M) * (x : ZMod M)) := by
  rw [stageRes_def]
  ext z
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_eraseDups,
      List.mem_map]
  constructor
  · rintro ⟨a, ⟨x, hxs, rfl⟩, hza⟩
    refine ⟨x, hxs, ?_⟩
    rw [← hza, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
        xres_cast M hM x, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
  · rintro ⟨x, hxs, hcx⟩
    refine ⟨_, ⟨x, hxs, rfl⟩, ?_⟩
    rw [← hcx, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
        xres_cast M hM x, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]

/-- `setBits` = residus `< M` dont le bit est `1`. -/
theorem mem_setBits (M : Nat) (bits r : Nat) :
    r ∈ setBits M bits ↔ r < M ∧ bits.testBit r = true := by
  rw [setBits, List.mem_filter, List.mem_range]

/-- The rotated bitmap encodes the same modular sumset as `step`. -/
theorem step_bits (M : Nat) (hM : 0 < M) (acc : Nat)
    (stage : List Nat) :
    (setBits M (step M acc stage)).toFinset
      = (setBits M acc).toFinset ∪
        Finset.image₂ (fun r s => (r + s) % M) (setBits M acc).toFinset
          stage.toFinset := by
  ext r
  simp only [List.mem_toFinset, mem_setBits, Finset.mem_union, Finset.mem_image₂]
  constructor
  · rintro ⟨hr, h⟩
    rcases (A084030Bitmap.step_spec hr stage).1 h with h | ⟨s, hs, t, ht, h, hm⟩
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨t, ⟨ht, h⟩, s, hs, hm⟩
  · rintro (⟨hr, h⟩ | ⟨t, ⟨ht, h⟩, s, hs, rfl⟩)
    · exact ⟨hr, (A084030Bitmap.step_spec hr stage).2 (Or.inl h)⟩
    · have hr := Nat.mod_lt (t + s) hM
      exact ⟨hr, (A084030Bitmap.step_spec hr stage).2 (Or.inr ⟨s, hs, t, ht, h, rfl⟩)⟩

/-- `image₂ ((r+s) % M)` puis `Nat.cast` = somme pointwise des images. -/
theorem image₂_cast (M : Nat) (A B : Finset Nat) :
    (Finset.image₂ (fun r s => (r + s) % M) A B).image
        (fun (r : ℕ) => (r : ZMod M))
      = (A.image fun (r : ℕ) => (r : ZMod M))
        + (B.image fun (s : ℕ) => (s : ZMod M)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_image₂, Finset.mem_add]
  constructor
  · rintro ⟨p, ⟨a, ha, b, hb, rfl⟩, hza⟩
    refine ⟨(a : ZMod M), ⟨a, ha, rfl⟩, (b : ZMod M), ⟨b, hb, rfl⟩,
      ?_⟩
    rw [← hza, ZMod.natCast_mod, Nat.cast_add]
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, huv⟩
    refine ⟨(a + b) % M, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [← huv, ZMod.natCast_mod, Nat.cast_add]

/-- `step` = somme de Minkowski `ZMod` avec `stage ∪ {0}`. -/
theorem step_image (M : Nat) (hM : 0 < M) (acc : Nat)
    (stage : List Nat) :
    ((setBits M (step M acc stage)).toFinset.image
        fun (r : ℕ) => (r : ZMod M))
      = ((setBits M acc).toFinset.image fun (r : ℕ) => (r : ZMod M))
        + ({0} ∪ stage.toFinset.image fun (s : ℕ) => (s : ZMod M)) := by
  rw [step_bits M hM acc stage, Finset.image_union,
      image₂_cast M, Finset.add_union, Finset.singleton_zero,
      add_zero]

/-- Un etage de plus dans `coverBits` = `step` avec `stageRes (j+1)`. -/
theorem coverBits_succ (M g : Nat) (xs : List Int) (j : Nat) :
    coverBits M g xs (j + 1)
      = step M (coverBits M g xs j) (stageRes M (j + 1) g xs) := by
  unfold coverBits
  rw [List.range_succ, List.foldl_append]
  simp

/-- `coverBits jmax` = bits de la somme de Minkowski des `jmax` etages. -/
theorem coverBits_image (M g : Nat) (hM : 0 < M) (xs : List Int) :
    ∀ jmax : Nat,
      ((setBits M (coverBits M g xs jmax)).toFinset.image
          fun (r : ℕ) => (r : ZMod M))
        = ∑ j ∈ Finset.range jmax, stageSet M (j+1) g xs := by
  intro jmax
  induction jmax with
  | zero =>
    have h0 : coverBits M g xs 0 = 1 := rfl
    have h1 : (setBits M 1).toFinset = {0} := by
      ext r
      rw [List.mem_toFinset, mem_setBits, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hb⟩
        exact Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
      · intro hr
        rw [hr]
        exact ⟨hM, Nat.testBit_one_eq_true_iff_self_eq_zero.mpr rfl⟩
    rw [h0, h1, Finset.image_singleton, Nat.cast_zero,
        Finset.range_zero, Finset.sum_empty, Finset.singleton_zero]
  | succ jmax ih =>
    rw [coverBits_succ, step_image M hM,
        stageRes_image M (jmax+1) g hM xs, ih]
    exact (Finset.sum_range_succ
      (fun j => stageSet M (j+1) g xs) jmax).symm

/-- PONT : `checkCoverB M g xs k = true` ⟹ la somme de Minkowski des
    `k` etages couvre `ZMod M` entier (forme `card = M`). -/
theorem coverB_to_finset (M g : Nat) [NeZero M] (xs : List Int) (k : Nat)
    (h : checkCoverB M g xs k = true) :
    ((Finset.range k).sum
      (fun j => stageSet M (j+1) g xs) : Finset (ZMod M)).card = M := by
  have hM : 0 < M := NeZero.pos M
  unfold checkCoverB at h
  have hcov : coverBits M g xs k = (1 <<< M) - 1 := beq_iff_eq.mp h
  rw [Nat.shiftLeft_eq, one_mul] at hcov
  have hsb : (setBits M (2 ^ M - 1)).toFinset = Finset.range M := by
    ext r
    rw [List.mem_toFinset, mem_setBits, Finset.mem_range,
        Nat.testBit_two_pow_sub_one]
    simp
  have huniv : ((setBits M (coverBits M g xs k)).toFinset.image
      fun (r : ℕ) => (r : ZMod M)) = Finset.univ := by
    rw [hcov, hsb]
    apply Finset.eq_univ_of_forall
    intro z
    rw [Finset.mem_image]
    refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
    have hv : ((z.val : ZMod M)).val = z.val :=
      ZMod.val_cast_of_lt (ZMod.val_lt z)
    exact ZMod.val_injective M hv
  have hsum := coverBits_image M g hM xs k
  rw [hsum] at huniv
  rw [huniv, Finset.card_univ, ZMod.card]

theorem stage_cover_small (M g : ℕ) [NeZero M] (hM : M ≤ 184)
    (hcop : Nat.Coprime M 10)
    (hg : g = 1 ∨ g = 3 ∨ g = 9)
    (hg3 : g = 1 ∨ g = 3 → ¬ (3 ∣ M)) :
    ∑ j ∈ Finset.range 6, stageSet M (j+1) g
      (if g = 1 then Xsmooth235 else Xsmooth25)
      = Finset.univ := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hmem : M ∈ List.range' 1 184 := by
    apply List.mem_range'.mpr
    exact ⟨M - 1, by omega, by omega⟩
  have hall := List.all_eq_true.mp stage_cover_small_aux
    M hmem
  have hcopb : Nat.gcd M 10 = 1 := hcop
  rw [hcopb] at hall
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or]
    at hall
  rw [Bool.and_eq_true] at hall
  obtain ⟨h13, h9⟩ := hall
  have huniv : ∀ S : Finset (ZMod M), S.card = M →
      S = Finset.univ := fun S hS =>
    Finset.eq_univ_of_card S (by rw [hS, ZMod.card])
  rcases hg with rfl | rfl | rfl
  · have h3b : Nat.gcd M 3 = 1 :=
      Nat.Coprime.gcd_eq_one (Nat.coprime_comm.mp
        (Nat.prime_three.coprime_iff_not_dvd.mpr
          (hg3 (Or.inl rfl))))
    rw [h3b] at h13
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at h13
    rw [if_pos rfl]
    exact huniv _ (coverB_to_finset M 1 Xsmooth235 6 h13.1)
  · have h3b : Nat.gcd M 3 = 1 :=
      Nat.Coprime.gcd_eq_one (Nat.coprime_comm.mp
        (Nat.prime_three.coprime_iff_not_dvd.mpr
          (hg3 (Or.inr rfl))))
    rw [h3b] at h13
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at h13
    rw [if_neg (by norm_num)]
    exact huniv _ (coverB_to_finset M 3 Xsmooth25 6 h13.2)
  · rw [if_neg (by norm_num)]
    exact huniv _ (coverB_to_finset M 9 Xsmooth25 6 h9)

set_option maxRecDepth 40000 in
/-- Pour les trois moduls du coin (11, 19, 23) : 2 etages de
    Xsmooth235 couvrent ZMod m entier (g = 1 dans ces cas). -/
theorem stage_cover_2 (M g : ℕ) [NeZero M] (xs : List ℤ)
    (hM : M = 11 ∨ M = 19 ∨ M = 23) (hg : g = 1)
    (hxs : xs = Xsmooth235) :
    ∑ j ∈ Finset.range 2, stageSet M (j + 1) g xs =
      Finset.univ := by
  subst hg; subst hxs
  rcases hM with rfl | rfl | rfl <;>
    apply Finset.eq_univ_of_card <;>
    rw [ZMod.card] <;>
    apply coverB_to_finset <;>
    decide

/-- Extraction du certificat : couverture en k <= m/27+1 etages
    pour M <= 184 hors coin. -/
theorem stage_cover_small' (m : ℕ) (hm : Nat.Coprime m 10)
    (hM : m / Nat.gcd 9 m ≤ 184)
    (hbad : ¬(m = 11 ∨ m = 19 ∨ m = 23)) :
    ∃ k ≤ m / 27 + 1,
      (∑ j ∈ Finset.range k,
        stageSet (m / Nat.gcd 9 m) (j + 1) (Nat.gcd 9 m)
          (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25)).card =
        m / Nat.gcd 9 m := by
  have hgpos : 0 < Nat.gcd 9 m :=
    Nat.gcd_pos_of_pos_left m (by norm_num)
  have hgm : Nat.gcd 9 m ∣ m := Nat.gcd_dvd_right 9 m
  have hgl9 : Nat.gcd 9 m ≤ 9 :=
    Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 9 m)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; norm_num at hm
    · exact h
  have hgl : Nat.gcd 9 m ≤ m := Nat.le_of_dvd hmpos hgm
  have hMpos : 0 < m / Nat.gcd 9 m := Nat.div_pos hgl hgpos
  haveI : NeZero (m / Nat.gcd 9 m) := ⟨Nat.ne_of_gt hMpos⟩
  have hm1656 : m ≤ 1656 := by
    calc m = m / Nat.gcd 9 m * Nat.gcd 9 m :=
          (Nat.div_mul_cancel hgm).symm
      _ ≤ 184 * 9 := Nat.mul_le_mul hM hgl9
      _ = 1656 := by norm_num
  have hmem : m ∈ List.range' 1 1656 :=
    List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩
  have hall := List.all_eq_true.mp stage_cover_small_aux' m hmem
  have hgcop : Nat.gcd m 10 = 1 := hm
  have hcopb : (Nat.gcd m 10 == 1) = true :=
    beq_iff_eq.mpr hgcop
  have hd11 : decide (m = 11) = false :=
    decide_eq_false_iff_not.mpr (fun h => hbad (Or.inl h))
  have hd19 : decide (m = 19) = false :=
    decide_eq_false_iff_not.mpr (fun h => hbad (Or.inr (Or.inl h)))
  have hd23 : decide (m = 23) = false :=
    decide_eq_false_iff_not.mpr (fun h => hbad (Or.inr (Or.inr h)))
  have hdM : decide (m / Nat.gcd 9 m ≤ 184) = true :=
    decide_eq_true_iff.mpr hM
  simp only [hcopb, Bool.not_true, hd11, hd19, hd23, hdM,
    Bool.false_or, Bool.or_self, Bool.or_false] at hall
  obtain ⟨k, hkmem, hk⟩ := List.any_eq_true.mp hall
  have hkl := List.mem_range.mp hkmem
  exact ⟨k, by omega,
    coverB_to_finset (m / Nat.gcd 9 m) (Nat.gcd 9 m)
      (if Nat.gcd 9 m = 1 then Xsmooth235 else Xsmooth25) k hk⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Certificat de la table witCorner : pour m in {11,19,23},
    L in {7,8,9}, r0 <= 4 et tout residu tv, une entree
    (m, L, tv, code) donne u_e = code/10^e%10 <= 8 de somme
    4L+r0 et de fibre congru a tv. -/
theorem witCorner_all :
    (([11, 19, 23] : List ℕ).all fun m =>
      (List.range' 7 3).all fun L =>
        (List.range 5).all fun r0 =>
          (List.range m).all fun tv =>
            witCorner.any fun e =>
              (e.1 == m) && (e.2.1 == L) && (e.2.2.1 == tv) &&
              (List.range L).all (fun i =>
                decide (e.2.2.2 / 10 ^ i % 10 ≤ 8)) &&
              (((List.range L).map fun i =>
                e.2.2.2 / 10 ^ i % 10).sum == 4 * L + r0) &&
              (fibre (fun i => e.2.2.2 / 10 ^ i % 10) L % m == tv)
            ) = true := by
  decide

/-- Extraction d'un temoin de la table pour le coin. -/
theorem corner_witness (m : ℕ) [NeZero m] (t : ZMod m)
    (L r0 : ℕ) (hL7 : 7 ≤ L) (hL9 : L ≤ 9) (hr0 : r0 ≤ 4)
    (hbad : m = 11 ∨ m = 19 ∨ m = 23) :
    ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
      ((List.range L).map u).sum = 4 * L + r0 ∧
      ((fibre u L : ZMod m) = t) := by
  have hall := List.all_eq_true.mp witCorner_all
  have hm' : m ∈ ([11, 19, 23] : List ℕ) := by
    rcases hbad with rfl | rfl | rfl <;> decide
  have h1 := hall m hm'
  have hL' : L ∈ List.range' 7 3 := by
    apply List.mem_range'.mpr
    exact ⟨L - 7, by omega, by omega⟩
  have h2 := List.all_eq_true.mp h1 L hL'
  have hr0' : r0 ∈ List.range 5 :=
    List.mem_range.mpr (by omega)
  have h3 := List.all_eq_true.mp h2 r0 hr0'
  have htv : t.val ∈ List.range m :=
    List.mem_range.mpr (ZMod.val_lt t)
  have h4 := List.all_eq_true.mp h3 t.val htv
  obtain ⟨e, _he, hbool⟩ := List.any_eq_true.mp h4
  obtain ⟨hbool, hfib⟩ := (Bool.and_eq_true _ _).mp hbool
  obtain ⟨hbool, hQ⟩ := (Bool.and_eq_true _ _).mp hbool
  obtain ⟨hbool, hall8⟩ := (Bool.and_eq_true _ _).mp hbool
  obtain ⟨hbool, hptv⟩ := (Bool.and_eq_true _ _).mp hbool
  obtain ⟨_hpm, _hpL⟩ := (Bool.and_eq_true _ _).mp hbool
  refine ⟨fun i => e.2.2.2 / 10 ^ i % 10, fun i hi => ?_, ?_, ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp hall8 i
      (List.mem_range.mpr hi))
  · exact beq_iff_eq.mp hQ
  · have hf := beq_iff_eq.mp hfib
    have hceq : ((fibre (fun i => e.2.2.2 / 10 ^ i % 10) L : ℕ) :
        ZMod m) = (t.val : ZMod m) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      rw [Nat.mod_eq_of_lt (ZMod.val_lt t)]
      exact hf
    rw [hceq, ZMod.natCast_rightInverse]

/-- La fibre de la base ubase vaut 5L+r0 modulo g | 9 :
    chaque (1+u_e).10^e vaut (1+u_e) mod g car 10 ≡ 1 (mod g). -/
theorem fibre_ubase_mod (s r0 L g : ℕ) (hr0 : r0 ≤ 4)
    (hL : 3 * s + 4 ≤ L) (hg : g ∣ 9) [NeZero g] :
    ((fibre (ubase s r0) L : ℕ) : ZMod g) =
      ((5 * L + r0 : ℕ) : ZMod g) := by
  have h9 : (9 : ZMod g) = 0 := by
    simpa using (CharP.cast_eq_zero_iff (ZMod g) g 9).mpr hg
  have h10 : (10 : ZMod g) = 1 := by
    have e : (10 : ZMod g) = 9 + 1 := by norm_num
    rw [e, h9, zero_add]
  have hsum : ((List.range L).map (ubase s r0)).sum =
      4 * L + r0 := ubase_sum s r0 L hr0 hL
  have hsumm : ∀ e ∈ Finset.range L,
      (((1 + ubase s r0 e) * 10 ^ e : ℕ) : ZMod g) =
        1 + (ubase s r0 e : ZMod g) := by
    intro e _
    push_cast
    rw [h10, one_pow, mul_one]
  have hFE : ((List.range L).map (ubase s r0)).sum =
      ∑ e ∈ Finset.range L, ubase s r0 e := by
    clear hL hsum hsumm
    induction L with
    | zero => simp
    | succ n ih =>
      rw [List.sum_range_succ, ih, Finset.sum_range_succ]
  rw [fibre_val, Nat.cast_sum, Finset.sum_congr rfl hsumm]
  -- Σ (1 + u_e) = L + Σ u_e = 5L + r0 dans ZMod g
  rw [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, ← hFE, hsum, ← Nat.cast_add]
  congr 1
  ring

theorem residue_reach (m : ℕ) (hm : Nat.Coprime m 10)
    (t : ZMod m) (L r0 : ℕ)
    (hL : 3 * (m / 27 + 1) + 4 ≤ L) (hr0 : r0 ≤ 4)
    (hcos : ∃ c : ℤ, t = ((5 * L + r0 : ℕ) : ZMod m) +
        ((Nat.gcd 9 m : ℕ) : ZMod m) * (c : ZMod m)) :
    ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
      ((List.range L).map u).sum = 4 * L + r0 ∧
      ((fibre u L : ZMod m) = t) := by
  obtain ⟨c, hcos⟩ := hcos
  set g := Nat.gcd 9 m with hgdef
  set M := m / g with hMdef
  have hg9 : g = 1 ∨ g = 3 ∨ g = 9 := gcd9mem m
  have hg9d : g ∣ 9 := Nat.gcd_dvd_left 9 m
  have hgm : g ∣ m := Nat.gcd_dvd_right 9 m
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left m (by norm_num)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; norm_num at hm
    · exact h
  have hMg : m = M * g := (Nat.div_mul_cancel hgm).symm
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hMg; omega
    · exact h
  haveI : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  haveI : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  haveI : NeZero g := ⟨Nat.ne_of_gt hpos⟩
  have hMd : M ∣ m := ⟨g, hMg⟩
  have hcopM : Nat.Coprime M 10 :=
    Nat.Coprime.coprime_dvd_left hMd hm
  -- g ∈ {1,3} → 3 ∤ M
  have h3M : g = 1 ∨ g = 3 → ¬ (3 ∣ M) := by
    intro hgc h3M'
    rcases hgc with hg1 | hg3'
    · have h3m : 3 ∣ m := h3M'.trans hMd
      have h3g : 3 ∣ g := Nat.dvd_gcd (by norm_num) h3m
      rw [hg1] at h3g; norm_num at h3g
    · obtain ⟨k', hk'⟩ := h3M'
      have h9m : 9 ∣ m := ⟨k', by rw [hMg, hg3', hk']; ring⟩
      have h9g : 9 ∣ g := Nat.dvd_gcd (dvd_refl 9) h9m
      rw [hg3'] at h9g; norm_num at h9g
  -- jeu d'unites selon g
  set xs := if g = 1 then Xsmooth235 else Xsmooth25 with hxsdef
  have hxsu : ∀ x ∈ xs, IsUnit (x : ZMod M) := by
    intro x hx
    rcases hg9 with h | h | h
    · rw [if_pos h] at hxsdef; rw [hxsdef] at hx
      have h3c : Nat.Coprime M 3 := Nat.coprime_comm.mp
        (Nat.prime_three.coprime_iff_not_dvd.mpr (h3M (Or.inl h)))
      exact xunit235 M (hcopM.mul_right h3c) x hx
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      exact xunit25 M hcopM x hx
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      exact xunit25 M hcopM x hx
  have hnd : xs.Nodup := by
    rcases hg9 with h | h | h
    · rw [if_pos h] at hxsdef; rw [hxsdef]; decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef]; decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef]; decide
  have hxb : ∀ x ∈ xs, |x| ≤ 92 := by
    intro x hx
    rcases hg9 with h | h | h
    · rw [if_pos h] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
  have hx0 : ∀ x ∈ xs, x ≠ 0 := by
    intro x hx
    rcases hg9 with h | h | h
    · rw [if_pos h] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
    · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hx
      fin_cases hx <;> decide
  have hsq : M ≤ (m / 27 + 1) * xs.length + 1 := by
    rcases hg9 with h | h | h
    · have hlen : xs.length = 28 := by
        rw [if_pos h] at hxsdef; rw [hxsdef]; decide
      rw [hlen, hMdef, h, Nat.div_one]; omega
    · have hlen : xs.length = 16 := by
        rw [if_neg (by omega)] at hxsdef; rw [hxsdef]; decide
      rw [hlen, hMdef, h]; omega
    · have hlen : xs.length = 16 := by
        rw [if_neg (by omega)] at hxsdef; rw [hxsdef]; decide
      rw [hlen, hMdef, h]; omega
  have hunit : IsUnit ((9 / g : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (scalar_unit m)
  have h10u : IsUnit ((10 : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_comm.mp hcopM)
  have htail : ∀ s : ℕ, 3 * s + 4 ≤ L →
      ∑ j ∈ Finset.range s, stageSet M (j + 1) g xs = Finset.univ →
      ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
        ((List.range L).map u).sum = 4 * L + r0 ∧
        ((fibre u L : ZMod m) = t) := by
    intro s hs4' hkcov
    -- fibre ubase ≡ 5L+r0 (mod g)
    have hfibg : ((fibre (ubase s r0) L : ℕ) : ZMod g) =
        ((5 * L + r0 : ℕ) : ZMod g) :=
      fibre_ubase_mod s r0 L g hr0 hs4' hg9d
    -- g | fibre ubase - (5L+r0) en entiers
    have hgdvd : (g : ℤ) ∣
        (fibre (ubase s r0) L : ℤ) - (5 * L + r0 : ℤ) := by
      have hZ : ((fibre (ubase s r0) L : ℤ) : ZMod g) =
          ((5 * L + r0 : ℤ) : ZMod g) := by
        exact_mod_cast hfibg
      rw [ZMod.intCast_eq_intCast_iff] at hZ
      exact Int.modEq_iff_dvd.mp hZ.symm
    set B' := ((fibre (ubase s r0) L : ℤ) - (5 * L + r0 : ℤ)) / g
      with hB'def
    have hgB : g * B' =
        (fibre (ubase s r0) L : ℤ) - (5 * L + r0 : ℤ) := by
      have h := Int.ediv_mul_cancel hgdvd
      rw [← hB'def] at h; rw [mul_comm] at h; exact h
    -- cible : c - B' dans ZMod M
    set ct := ((c - B' : ℤ) : ZMod M) with hctdef
    have hctu : ct ∈
        ∑ j ∈ Finset.range s, stageSet M (j+1) g xs := by
      rw [hkcov]; exact Finset.mem_univ _
    obtain ⟨f, hf, hfsum⟩ := (mem_sum_range
      (fun j => stageSet M (j+1) g xs) ct s).mp hctu
    -- valeur de grille x_j par etage
    have hxj : ∀ j : ℕ, ∃ x : ℤ, (x = 0 ∨ x ∈ xs) ∧
        (j < s → f j = ((9/g : ℕ) * 10^(3*(j+1)) : ZMod M) *
          (x : ZMod M)) := by
      intro j
      by_cases hj : j < s
      · have hmem := hf j hj
        rw [stageSet, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image] at hmem
        rcases hmem with h0 | ⟨x, hxs, hfx⟩
        · exact ⟨0, Or.inl rfl, fun _ => by rw [h0]; simp⟩
        · exact ⟨x, Or.inr (List.mem_toFinset.mp hxs), fun _ => hfx.symm⟩
      · exact ⟨0, Or.inl rfl, fun h => absurd h hj⟩
    choose xj hxj using hxj
    have hxg : ∀ j < s, (xj j = 0) ∨ ∃ d1 d2 : ℤ,
        -4 ≤ d1 ∧ d1 ≤ 4 ∧ -4 ≤ d2 ∧ d2 ≤ 4 ∧
        -4 ≤ d1+d2 ∧ d1+d2 ≤ 4 ∧ xj j = d1 + 11 * d2 := by
      intro j hj
      rcases (hxj j).1 with h0 | hxs
      · exact Or.inl h0
      · right
        have hxg' : xj j ∈ Xgrid := by
          rcases hg9 with h | h | h
          · rw [if_pos h] at hxsdef; rw [hxsdef] at hxs
            exact Xsmooth235_sub _ hxs
          · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hxs
            exact Xsmooth25_sub _ hxs
          · rw [if_neg (by omega)] at hxsdef; rw [hxsdef] at hxs
            exact Xsmooth25_sub _ hxs
        obtain ⟨d1, d2, ha, hb, hc2, hd2, he, hf2, heq, -⟩ :=
          (Xgrid_mem_iff _).mp hxg'
        exact ⟨d1, d2, ha, hb, hc2, hd2, he, hf2, heq⟩
    obtain ⟨u, hu8, hsum, hfib⟩ :=
      build_u s r0 L hs4' hr0 xj hxg
    -- S = Σ (9/g).10^{3i}.x_j ; (S : ZMod M) = ct
    set S := ∑ j ∈ Finset.range s,
      ((9/g : ℕ) : ℤ) * 10^(3*(j+1)) * xj j with hSdef
    have hSM : (S : ZMod M) = ct := by
      rw [hfsum, hSdef]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, Int.cast_ofNat, Nat.cast_pow,
        Nat.cast_ofNat]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [(hxj j).2 hj] <;> ring_nf
    -- g*S ≡ g*(c-B') (mod m)
    have hgm2 : (g : ℤ) * S ≡ (g : ℤ) * (c - B')
        [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd, ← mul_sub]
      have hmod : S ≡ (c - B') [ZMOD (M : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff ..).mp hSM
      have hdvd := mul_dvd_mul_left (g : ℤ)
        (Int.modEq_iff_dvd.mp hmod)
      have hgi : (g : ℤ) * (M : ℤ) = (m : ℤ) := by
        rw [mul_comm, ← Int.natCast_mul, ← hMg]
      rwa [hgi] at hdvd
    -- fibre u ≡ (5L+r0) + g*c (mod m)
    have hfinal : (fibre u L : ℤ) ≡
        ((5 * L + r0 : ℕ) : ℤ) + (g : ℤ) * c
        [ZMOD (m : ℤ)] := by
      have h9S : (∑ j ∈ Finset.range s,
          9 * 10 ^ (3*(j+1)) * xj j : ℤ) = g * S := by
        rw [hSdef, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have h99 : (9 : ℤ) =
            (g : ℤ) * ((9/g : ℕ) : ℤ) := by
          have h99' := Nat.div_mul_cancel hg9d
          rw [mul_comm] at h99'
          exact_mod_cast h99'.symm
        rw [h99]; ring
      rw [hfib, h9S]
      have hub : (fibre (ubase s r0) L : ℤ) =
          (5 * L + r0 : ℤ) + (g : ℤ) * B' := by
        have h := hgB; omega
      rw [hub]
      have h2 : (g:ℤ)*B' + (g:ℤ)*S ≡ (g:ℤ)*c
          [ZMOD (m:ℤ)] := by
        have e := hgm2.add_right ((g:ℤ)*B')
        have e2 : (g:ℤ)*B' + (g:ℤ)*S =
            (g:ℤ)*S + (g:ℤ)*B' := add_comm _ _
        have e3 : (g:ℤ)*c =
            (g:ℤ)*(c-B') + (g:ℤ)*B' := by ring
        rwa [e2, e3]
      have e := h2.add_left ((5 * L + r0 : ℕ) : ℤ)
      rwa [show (5 * L + r0 : ℤ) + (g:ℤ)*B' + (g:ℤ)*S =
          (5*L+r0:ℤ) + ((g:ℤ)*B' + (g:ℤ)*S) from by ring]
    refine ⟨u, hu8, hsum, ?_⟩
    have hcast : ((fibre u L : ℤ) : ZMod m) =
        ((((5 * L + r0 : ℕ) : ℤ) + (g : ℤ) * c : ℤ) :
          ZMod m) :=
      (ZMod.intCast_eq_intCast_iff ..).mpr hfinal
    push_cast at hcast
    rw [hcast, hcos]
    push_cast <;> ring
  -- aiguillage : coin {11,19,23} / M > 184 / machine M ≤ 184
  by_cases hbad : m = 11 ∨ m = 19 ∨ m = 23
  · by_cases hL10 : 10 ≤ L
    · rcases hbad with rfl | rfl | rfl <;>
        refine htail 2 (by omega) ?_
      all_goals
        have hg1 : g = 1 := by rw [hgdef]; decide
        rw [hg1, Nat.div_one] at hMdef
        have hxs1 : xs = Xsmooth235 := by
          rw [if_pos hg1] at hxsdef; exact hxsdef
        refine stage_cover_2 M g xs ?_ hg1 hxs1
        rw [hMdef]; decide
    · push_neg at hL10
      exact corner_witness m t L r0
        (by rcases hbad with rfl | rfl | rfl <;> omega)
        (by omega) hr0 hbad
  · by_cases hM184 : 184 < M
    · exact htail (m / 27 + 1) hL
        (stage_cover M g xs.length (m / 27 + 1) xs hM184 hunit
          h10u hxsu hnd hxb hx0 (le_refl _) hsq)
    · push_neg at hM184
      have hM' : m / Nat.gcd 9 m ≤ 184 := by
        rw [← hgdef, ← hMdef]; exact hM184
      obtain ⟨k, hks, hkc⟩ := stage_cover_small' m hm hM' hbad
      refine htail k (by omega) ?_
      apply Finset.eq_univ_of_card
      rw [ZMod.card]
      exact hkc

theorem coverage (m : ℕ) (hm : Nat.Coprime m 10) (t : ZMod m) :
    ∃ C : ℕ, C ≤ m / 9 + 7 ∧ ∀ L : ℕ, C ≤ L → ∀ r0 : ℕ, r0 ≤ 4 →
      (∃ c : ℤ, t = ((5 * L + r0 : ℕ) : ZMod m) +
          ((Nat.gcd 9 m : ℕ) : ZMod m) * (c : ZMod m)) →
      ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
        ((List.range L).map u).sum = 4 * L + r0 ∧
        ((fibre u L : ZMod m) = t) := by
  refine ⟨3 * (m / 27 + 1) + 4, by omega, ?_⟩
  intro L hL r0 hr0 hcos
  exact residue_reach m hm t L r0 hL hr0 hcos

/-- Existence conditionnelle : sous l hypothese de
    couverture, n = R.m avec R | 10^d se traite par
    bloc bas + fibre + CRT. La somme des chiffres exige
    sigma H = n - sigma B, i.e. somme u_e = K. -/
theorem existence_step (n R m B d : ℕ) (hn : n = R * m)
    (hRc : Nat.Coprime R m) (hR10 : R ∣ 10 ^ d)
    (hRB : R ∣ B) (hBl : (Nat.digits 10 B).length = d) (hB0 : B ≠ 0)
    (hBn : allNonzero B)
    (L : ℕ) (u : ℕ → ℕ) (hu : ∀ e < L, u e ≤ 8)
    (hres : (fibre u L : ZMod m) * (10 : ZMod m) ^ d + (B : ZMod m) = 0)
    (hsum : sigma10 B + sigma10 (fibre u L) = n)
    (hlen2 : 2 ≤ d + L)
    (hfibre_nz : allNonzero (fibre u L)) :
    ∃ N : ℕ, n ∣ N ∧ allNonzero N ∧ sigma10 N = n ∧
        (Nat.digits 10 N).length ≥ 2 := by
  have hdiv : n ∣ B + 10 ^ d * fibre u L := by
    rw [hn]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hRc
    · exact dvd_concat_base R B _ d hR10 hRB
    · have hz : ((B + 10 ^ d * fibre u L : ℕ) : ZMod m) = 0 := by
        push_cast
        linear_combination hres
      exact (CharP.cast_eq_zero_iff (ZMod m) m _).mp hz
  refine ⟨B + 10 ^ d * fibre u L, hdiv, ?_, ?_, ?_⟩
  · rw [← hBl, nonzero_concat B _ hB0, hBn, hfibre_nz]; rfl
  · rw [← hBl, sigma_concat B _ hB0]; exact hsum
  · rw [← hBl, digits_concat B _ hB0, List.length_append]
    have hfL : (Nat.digits 10 (fibre u L)).length = L := by
      rw [fibre_digits u L hu, List.length_map, List.length_range]
    rw [hfL, hBl]; exact hlen2

/-- Raccord : pour n = R*m (R | 10^d, gcd(R,m)=1, m cop 10),
    bloc bas B + fibre de couverture a somme fixee
    L + K = n - sigma B, K <= 4L. -/
theorem existence_Rm (n R m : ℕ) (hn : n = R * m)
    (hRc : Nat.Coprime R m) (hm : Nat.Coprime m 10)
    (d : ℕ) (hR10 : R ∣ 10 ^ d)
    (B : ℕ) (hRB : R ∣ B) (hBl : (Nat.digits 10 B).length = d)
    (hB0 : B ≠ 0) (hBn : allNonzero B)
    (hsig : sigma10 B < n)
    (L K : ℕ) (hLK : L + K = n - sigma10 B)
    (hm1 : 1 < m)
    (hcov : ∀ t : ZMod m, (∃ c : ℤ, t = ((L + K : ℕ) : ZMod m) +
        ((Nat.gcd 9 m : ℕ) : ZMod m) * (c : ZMod m)) →
      ∃ u : ℕ → ℕ, (∀ e < L, u e ≤ 8) ∧
      ((List.range L).map u).sum = K ∧ (fibre u L : ZMod m) = t)
    (hLge : 2 ≤ d + L) :
    ∃ N : ℕ, n ∣ N ∧ allNonzero N ∧ sigma10 N = n ∧
        (Nat.digits 10 N).length ≥ 2 := by
  -- cible t = -B . (10^d)^{-1} dans ZMod m
  have hunit : IsUnit ((10 : ZMod m) ^ d) := by
    apply IsUnit.pow
    exact (ZMod.isUnit_iff_coprime 10 m).mpr (Nat.coprime_comm.mp hm)
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  set t : ZMod m := -(B : ZMod m) * v with ht
  have htgt : t * (10 : ZMod m) ^ d + (B : ZMod m) = 0 := by
    rw [ht, mul_assoc]
    have hv' : (v : ZMod m) * (10 : ZMod m) ^ d = 1 := by
      rw [mul_comm]; exact hv
    rw [hv']; simp
  -- condition de coset : t = ↑(L+K) + g.c (mod m)
  have hcosB : ∃ c : ℤ, t = ((L + K : ℕ) : ZMod m) +
      ((Nat.gcd 9 m : ℕ) : ZMod m) * (c : ZMod m) := by
    haveI : NeZero m := ⟨by omega⟩
    have hg9 : Nat.gcd 9 m ∣ 9 := Nat.gcd_dvd_left 9 m
    have hgm : Nat.gcd 9 m ∣ m := Nat.gcd_dvd_right 9 m
    set g := Nat.gcd 9 m
    have hmodg : B ≡ sigma10 B [MOD g] := by
      have h9 : (9 : ℤ) ∣ (sigma10 B : ℤ) - B :=
        Nat.ModEq.dvd (Nat.modEq_nine_digits_sum B)
      have hg9z : (g : ℤ) ∣ 9 := Int.natCast_dvd_natCast.mpr hg9
      exact Nat.modEq_of_dvd (dvd_trans hg9z h9)
    have hcast : ZMod.castHom hgm (ZMod g) t =
        ((L + K : ℕ) : ZMod g) := by
      have hcv : ZMod.castHom hgm (ZMod g) v = 1 := by
        have hmul := congrArg (ZMod.castHom hgm (ZMod g)) hv
        rw [map_mul, map_one] at hmul
        have h10d : ZMod.castHom hgm (ZMod g)
            ((10 : ZMod m) ^ d) = 1 := by
          rw [map_pow]
          have h10g : ((10 : ℕ) : ZMod g) = 1 := by
            rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
            exact (Nat.modEq_zero_iff_dvd.mpr hg9).add
              (Nat.ModEq.refl 1)
          rw [show (10 : ZMod m) = ((10 : ℕ) : ZMod m) from rfl,
              map_natCast, h10g, one_pow]
        rw [h10d, one_mul] at hmul
        exact hmul
      have hBg : ((B : ℕ) : ZMod g) = ((sigma10 B : ℕ) : ZMod g) := by
        rw [ZMod.natCast_eq_natCast_iff]; exact hmodg
      have hLKg : ((L + K : ℕ) : ZMod g) =
          -((sigma10 B : ℕ) : ZMod g) := by
        have hsum : L + K + sigma10 B = n := by omega
        have hgn : g ∣ n := dvd_trans hgm ⟨R, by rw [mul_comm]; exact hn⟩
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, hsum]
        exact (CharP.cast_eq_zero_iff (ZMod g) g n).mpr hgn
      rw [ht, map_mul, map_neg, map_natCast, hcv, mul_one, hBg, hLKg]
    -- (t - ↑V).val divisible par g -> le coset c
    set z := t - ((L + K : ℕ) : ZMod m)
    have hz : ZMod.castHom hgm (ZMod g) z = 0 := by
      rw [map_sub, hcast, map_natCast, sub_self]
    have hcv2 : ZMod.castHom hgm (ZMod g) z =
        ((z.val : ℕ) : ZMod g) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcv2] at hz
    have hdv : g ∣ z.val :=
      (CharP.cast_eq_zero_iff (ZMod g) g z.val).mp hz
    refine ⟨((z.val / g : ℕ) : ℤ), ?_⟩
    have ht2 : t = ((L + K : ℕ) : ZMod m) + z :=
      (add_sub_cancel _ _).symm
    rw [ht2]; congr 1
    rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hdv,
        ZMod.natCast_zmod_val]
  obtain ⟨u, hu8, huK, hut⟩ := hcov t hcosB
  refine existence_step n R m B d hn hRc hR10 hRB hBl hB0 hBn
    L u hu8 ?_ ?_ hLge ?_
  · rw [hut]; exact htgt
  · have hfs := fibre_sigma u L hu8
    rw [huK] at hfs
    have : sigma10 B + (L + K) = n := by omega
    rw [hfs]; omega
  · have hfd := fibre_digits u L hu8
    rw [allNonzero, List.all_eq_true]
    intro x hx
    rw [hfd] at hx
    rw [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    simp

/-- Decomposition n = R.m : on retire de n toute la 2-partie puis
    toute la 5-partie ; 10 non-divisant n force l'une des deux
    a etre 1, donc R = 2^d ou R = 5^d, et gcd(m,10) = 1. -/
theorem decomp_Rm (n : ℕ) (hn0 : n ≠ 0) (h10 : ¬ 10 ∣ n) :
    ∃ R m d : ℕ, n = R * m ∧ Nat.Coprime m 10 ∧ R ∣ 10 ^ d ∧
      Nat.Coprime R m ∧ (R = 2 ^ d ∨ R = 5 ^ d) := by
  set q1 := Nat.divMaxPow n 2 with hq1
  set a := padicValNat 2 n with ha
  have hq1n : q1 * 2 ^ a = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have h2q1 : ¬ 2 ∣ q1 := Nat.not_dvd_divMaxPow (by norm_num) hn0
  have hq10 : q1 ≠ 0 := by
    intro h; rw [h, Nat.zero_mul] at hq1n; exact hn0 hq1n.symm
  set m := Nat.divMaxPow q1 5 with hm
  set b := padicValNat 5 q1 with hb
  have hmq : m * 5 ^ b = q1 := Nat.divMaxPow_mul_pow_padicValNat 5 q1
  have h5m : ¬ 5 ∣ m := Nat.not_dvd_divMaxPow (by norm_num) hq10
  have hmq1 : m ∣ q1 := ⟨5 ^ b, hmq.symm⟩
  have h2m : ¬ 2 ∣ m := fun h => h2q1 (h.trans hmq1)
  -- a et b ne sont pas tous deux >= 1 (sinon 10 | n)
  have hab : a = 0 ∨ b = 0 := by
    rcases Nat.eq_zero_or_pos a with h | ha1
    · exact Or.inl h
    rcases Nat.eq_zero_or_pos b with h | hb1
    · exact Or.inr h
    exfalso; apply h10
    have h2an : 2 ^ a ∣ n := ⟨q1, by rw [← hq1n]; ring⟩
    have h2n : 2 ∣ n := dvd_trans (dvd_pow_self 2 ha1.ne') h2an
    have h5bn : 5 ^ b ∣ n := ⟨m * 2 ^ a, by rw [← hq1n, ← hmq]; ring⟩
    have h5n : 5 ∣ n := dvd_trans (dvd_pow_self 5 hb1.ne') h5bn
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by norm_num : Nat.Coprime 2 5) h2n h5n
    exact this
  have h2 : Nat.Coprime m 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr h2m).symm
  have h5 : Nat.Coprime m 5 :=
    ((Nat.prime_five.coprime_iff_not_dvd).mpr h5m).symm
  refine ⟨2 ^ a * 5 ^ b, m, a + b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hq1n, ← hmq]; ring
  · have hc : Nat.Coprime m (2 * 5) := Nat.Coprime.mul_right h2 h5
    rwa [show (2 : ℕ) * 5 = 10 from rfl] at hc
  · have h10a : 2 ^ a ∣ 10 ^ a := pow_dvd_pow_of_dvd (by norm_num) a
    have h10b : 5 ^ b ∣ 10 ^ b := pow_dvd_pow_of_dvd (by norm_num) b
    have h2a5b : Nat.Coprime (2 ^ a) (5 ^ b) :=
      Nat.Coprime.pow_left a (Nat.Coprime.pow_right b
        (by norm_num : Nat.Coprime 2 5))
    have hd := Nat.Coprime.mul_dvd_of_dvd_of_dvd h2a5b
      (h10a.trans (pow_dvd_pow 10 (Nat.le_add_right a b)))
      (h10b.trans (pow_dvd_pow 10 (Nat.le_add_left b a)))
    exact hd
  · exact (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a h2) (Nat.Coprime.pow_right b h5)).symm
  · rcases hab with h0 | h0
    · refine Or.inr ?_; simp [h0]
    · refine Or.inl ?_; simp [h0]

namespace A084029

/-- Liste indicatrice : 1 exactement aux positions de I. -/
def indList (T : ℕ) (I : Finset ℕ) : List ℕ :=
  (List.range T).map fun k => if k ∈ I then (1 : ℕ) else 0

theorem indList_length (T : ℕ) (I : Finset ℕ) :
    (indList T I).length = T := by
  simp [indList]

theorem indList_getElem? {T : ℕ} (I : Finset ℕ) {k : ℕ}
    (hk : k < T) :
    (indList T I)[k]? = some (if k ∈ I then 1 else 0) := by
  simp only [indList, List.getElem?_map, List.getElem?_range hk,
    Option.map_some]

/-- La somme de l'indicatrice compte les positions filtrées. -/
private theorem map_ind_sum (I : Finset ℕ) (l : List ℕ) :
    (l.map fun k => if k ∈ I then (1 : ℕ) else 0).sum
      = (l.filter (· ∈ I)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter, ih]
      by_cases h : a ∈ I
      · simp [h]
        omega
      · simp [h]

/-- La somme de l'indicatrice vaut card I (I ⊆ range T). -/
theorem indList_sum {T : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.range T) :
    (indList T I).sum = I.card := by
  rw [indList, map_ind_sum]
  have hnd : ((List.range T).filter (· ∈ I)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter,
      List.toFinset_range]
  simp only [decide_eq_true_eq]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI]

/-- Injectivité de l'indicatrice sur les parties de range T. -/
theorem indList_inj {T : ℕ} {I₁ I₂ : Finset ℕ}
    (h1 : I₁ ⊆ Finset.range T) (h2 : I₂ ⊆ Finset.range T)
    (h : indList T I₁ = indList T I₂) : I₁ = I₂ := by
  ext k
  by_cases hk : k < T
  · have e : (indList T I₁)[k]? = (indList T I₂)[k]? :=
      congrArg (fun l => l[k]?) h
    rw [indList_getElem? I₁ hk, indList_getElem? I₂ hk] at e
    simp only [Option.some.injEq] at e
    by_cases h1k : k ∈ I₁ <;> by_cases h2k : k ∈ I₂ <;>
      simp_all
  · constructor <;> intro hkm
    · exact absurd (Finset.mem_range.mp (h1 hkm)) hk
    · exact absurd (Finset.mem_range.mp (h2 hkm)) hk

/-- Le bloc bas B : z zéros suivis de la liste indicatrice. -/
def witLo (z T : ℕ) (I : Finset ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate z 0 ++ indList T I)

/-- Valeur du bloc bas : B = 10^z · ofDigits(ind). -/
theorem witLo_val (z T : ℕ) (I : Finset ℕ) :
    witLo z T I = 10 ^ z * Nat.ofDigits 10 (indList T I) := by
  show Nat.ofDigits 10 (List.replicate z 0 ++ indList T I) = _
  rw [Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate]
  ring

/-- Chiffres de B (quand I contient T-1 : dernier = 1). -/
theorem witLo_digits {z T : ℕ} {I : Finset ℕ}
    (hT : T - 1 ∈ I) (hI : I ⊆ Finset.range T) :
    Nat.digits 10 (witLo z T I)
      = List.replicate z 0 ++ indList T I := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro d hd
    rw [List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨-, rfl⟩ | hd
    · norm_num
    · simp only [indList, List.mem_map] at hd
      obtain ⟨k, -, rfl⟩ := hd
      by_cases h : k ∈ I <;> simp [h]
  · intro hne
    have hT0 : T ≠ 0 := by
      rintro rfl
      simpa using hI hT
    have hin : indList T I ≠ [] := by
      simp [indList, hT0]
    simp only [List.getLast_append_of_ne_nil _ hin]
    simp [indList, hT]

theorem witLo_sigma {z T s : ℕ} {I : Finset ℕ}
    (hT : T - 1 ∈ I) (hI : I ⊆ Finset.range T)
    (hs : I.card = s) :
    (Nat.digits 10 (witLo z T I)).sum = s := by
  rw [witLo_digits hT hI, List.sum_append, indList_sum hI, hs]
  simp

/-- Le témoin complet : bloc bas ++ liste de la fibre. -/
def witN (z T LA : ℕ) (I : Finset ℕ) (u : ℕ → ℕ) : ℕ :=
  Nat.ofDigits 10 ((List.replicate z 0 ++ indList T I)
    ++ (List.range LA).map fun e => 1 + u e)

/-- Valeur : witN = witLo + 10^J · fibre. -/
theorem witN_val {z T LA J : ℕ} (I : Finset ℕ) (u : ℕ → ℕ)
    (hJ : z + T = J) :
    witN z T LA I u
      = witLo z T I + 10 ^ J * fibre u LA := by
  show Nat.ofDigits 10 ((List.replicate z 0 ++ indList T I)
        ++ (List.range LA).map fun e => 1 + u e)
      = Nat.ofDigits 10 (List.replicate z 0 ++ indList T I)
        + 10 ^ J
          * Nat.ofDigits 10 ((List.range LA).map fun e => 1 + u e)
  rw [Nat.ofDigits_append, List.length_append,
      List.length_replicate, indList_length, hJ]

/-- Chiffres de witN. -/
theorem witN_digits {z T LA : ℕ} {I : Finset ℕ} {u : ℕ → ℕ}
    (hu : ∀ e < LA, u e ≤ 8) (hI : I ⊆ Finset.range T)
    (hT : T - 1 ∈ I) :
    Nat.digits 10 (witN z T LA I u)
      = (List.replicate z 0 ++ indList T I)
        ++ (List.range LA).map fun e => 1 + u e := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro d hd
    rw [List.mem_append] at hd
    rcases hd with hd | hd
    · rw [List.mem_append, List.mem_replicate] at hd
      rcases hd with ⟨-, rfl⟩ | hd
      · norm_num
      · simp only [indList, List.mem_map] at hd
        obtain ⟨k, -, rfl⟩ := hd
        by_cases h : k ∈ I <;> simp [h]
    · rw [List.mem_map] at hd
      obtain ⟨e, he, rfl⟩ := hd
      have := hu e (List.mem_range.mp he)
      omega
  · intro hne
    have hT0 : T ≠ 0 := by
      rintro rfl
      simpa using hI hT
    have hin : indList T I ≠ [] := by
      simp [indList, hT0]
    by_cases hLA : LA = 0
    · subst hLA
      simp only [List.range_zero, List.map_nil, List.append_nil]
      simp only [List.getLast_append_of_ne_nil _ hin]
      simp [indList, hT]
    · have hLAne : ((List.range LA).map fun e => 1 + u e) ≠ [] := by
        simp [hLA]
      simp only [List.getLast_append_of_ne_nil _ hLAne,
        List.getLast_map, List.getLast_range]
      have := hu (LA - 1) (by omega)
      omega

/-- Solveur de fibre empaqueté : pour tout bloc bas B de somme
    s_B avec s_B + 5·LA = n et g = gcd(9,m) | n, il existe u
    (u_e ≤ 8, Σu = 4·LA) tel que B + 10^J · fibre u LA ≡ 0 [m].
    C'est le contenu du bloc coset de `existence_Rm`,
    reparamétré (L+K ↦ 5·LA+0). -/
theorem reach_fibre {m : ℕ} (hm : Nat.Coprime m 10) {LA J : ℕ}
    (hLA : 3 * (m / 27 + 1) + 4 ≤ LA) {n B s_B : ℕ}
    (hg : Nat.gcd 9 m ∣ n) (hBsig : (Nat.digits 10 B).sum = s_B)
    (hsum : s_B + 5 * LA = n) :
    ∃ u : ℕ → ℕ, (∀ e < LA, u e ≤ 8) ∧
      ((List.range LA).map u).sum = 4 * LA ∧
      ((fibre u LA : ZMod m) * (10 : ZMod m) ^ J
        + (B : ZMod m) = 0) := by
  haveI : NeZero m := ⟨by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; norm_num at hm
    · exact Nat.ne_of_gt h⟩
  have hunit : IsUnit ((10 : ZMod m) ^ J) :=
    IsUnit.pow _ ((ZMod.isUnit_iff_coprime 10 m).mpr
      (Nat.coprime_comm.mp hm))
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  set t : ZMod m := -(B : ZMod m) * v with ht
  have htgt : t * (10 : ZMod m) ^ J + (B : ZMod m) = 0 := by
    rw [ht, mul_assoc]
    have hv' : (v : ZMod m) * (10 : ZMod m) ^ J = 1 := by
      rw [mul_comm]; exact hv
    rw [hv']; simp
  -- condition de coset : t = ↑(5·LA+0) + g·c (mod m)
  have hcos : ∃ c : ℤ, t = ((5 * LA + 0 : ℕ) : ZMod m) +
      ((Nat.gcd 9 m : ℕ) : ZMod m) * (c : ZMod m) := by
    have hg9 : Nat.gcd 9 m ∣ 9 := Nat.gcd_dvd_left 9 m
    have hgm : Nat.gcd 9 m ∣ m := Nat.gcd_dvd_right 9 m
    set g := Nat.gcd 9 m
    haveI : NeZero g := ⟨Nat.ne_of_gt
      (Nat.gcd_pos_of_pos_left m (by norm_num))⟩
    have hmodg : B ≡ s_B [MOD g] := by
      have h9 : (9 : ℤ) ∣ (s_B : ℤ) - B := by
        rw [← hBsig]
        exact Nat.ModEq.dvd (Nat.modEq_nine_digits_sum B)
      have hg9z : (g : ℤ) ∣ 9 := Int.natCast_dvd_natCast.mpr hg9
      exact Nat.modEq_of_dvd (dvd_trans hg9z h9)
    have hcast : ZMod.castHom hgm (ZMod g) t =
        ((5 * LA + 0 : ℕ) : ZMod g) := by
      have hcv : ZMod.castHom hgm (ZMod g) v = 1 := by
        have hmul := congrArg (ZMod.castHom hgm (ZMod g)) hv
        rw [map_mul, map_one] at hmul
        have h10d : ZMod.castHom hgm (ZMod g)
            ((10 : ZMod m) ^ J) = 1 := by
          rw [map_pow]
          have h10g : ((10 : ℕ) : ZMod g) = 1 := by
            rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
            exact (Nat.modEq_zero_iff_dvd.mpr hg9).add
              (Nat.ModEq.refl 1)
          rw [show (10 : ZMod m) = ((10 : ℕ) : ZMod m) from rfl,
              map_natCast, h10g, one_pow]
        rw [h10d, one_mul] at hmul
        exact hmul
      have hBg : ((B : ℕ) : ZMod g) = ((s_B : ℕ) : ZMod g) := by
        rw [ZMod.natCast_eq_natCast_iff]; exact hmodg
      have hLKg : ((5 * LA + 0 : ℕ) : ZMod g) =
          -((s_B : ℕ) : ZMod g) := by
        have hsum' : 5 * LA + 0 + s_B = n := by omega
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, hsum']
        exact (CharP.cast_eq_zero_iff (ZMod g) g n).mpr hg
      rw [ht, map_mul, map_neg, map_natCast, hcv, mul_one, hBg, hLKg]
    -- (t - ↑(5LA+0)).val divisible par g -> le coset c
    set w := t - ((5 * LA + 0 : ℕ) : ZMod m)
    have hz : ZMod.castHom hgm (ZMod g) w = 0 := by
      rw [map_sub, hcast, map_natCast, sub_self]
    have hcv2 : ZMod.castHom hgm (ZMod g) w =
        ((w.val : ℕ) : ZMod g) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      rw [map_natCast]
    rw [hcv2] at hz
    have hdv : g ∣ w.val :=
      (CharP.cast_eq_zero_iff (ZMod g) g w.val).mp hz
    refine ⟨((w.val / g : ℕ) : ℤ), ?_⟩
    have ht2 : t = ((5 * LA + 0 : ℕ) : ZMod m) + w :=
      (add_sub_cancel _ _).symm
    rw [ht2]; congr 1
    rw [Int.cast_natCast, ← Nat.cast_mul,
        Nat.mul_div_cancel' hdv, ZMod.natCast_zmod_val]
  obtain ⟨u, hu8, huK, hut⟩ :=
    residue_reach m hm t LA 0 hLA (by norm_num) hcos
  refine ⟨u, hu8, ?_, ?_⟩
  · simpa using huK
  · rw [hut]; exact htgt

/-- L'ensemble O des positions de zéros du bloc bas :
    les G premières positions plus {x, y, w}. -/
def Oset (G : ℕ) (t : (ℕ × ℕ) × ℕ) : Finset ℕ :=
  Finset.range G ∪ ({t.1.1, t.1.2, t.2} : Finset ℕ)

/-- L'ensemble I des positions de 1 du bloc bas. -/
def Iset (T G : ℕ) (t : (ℕ × ℕ) × ℕ) : Finset ℕ :=
  Finset.range T \ Oset G t

/-- Le bloc bas B(t). -/
def Bf (z T G : ℕ) (t : (ℕ × ℕ) × ℕ) : ℕ :=
  witLo z T (Iset T G t)

/-- Le théorème pour n ≥ 131 : construction à deux blocs et
    famille cubique de triplets de positions de zéros. -/
theorem A084029_large (n : ℕ) (hn : 131 ≤ n) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s,
      n ∣ N ∧ (Nat.digits 10 N).length = n
        ∧ (Nat.digits 10 N).sum = n := by
  have hn0 : n ≠ 0 := by omega
  -- factorisation n = R·m, R = 2^a·5^b, gcd(m,10) = 1
  set q1 := Nat.divMaxPow n 2 with hq1
  set a := padicValNat 2 n with ha
  have hq1n : q1 * 2 ^ a = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have h2q1 : ¬ 2 ∣ q1 := Nat.not_dvd_divMaxPow (by norm_num) hn0
  have hq10 : q1 ≠ 0 := by
    intro h; rw [h, Nat.zero_mul] at hq1n; exact hn0 hq1n.symm
  set m := Nat.divMaxPow q1 5 with hm
  set b := padicValNat 5 q1 with hb
  have hmq : m * 5 ^ b = q1 := Nat.divMaxPow_mul_pow_padicValNat 5 q1
  have h5m : ¬ 5 ∣ m := Nat.not_dvd_divMaxPow (by norm_num) hq10
  have hmq1 : m ∣ q1 := ⟨5 ^ b, hmq.symm⟩
  have hq1n' : q1 ∣ n := ⟨2 ^ a, hq1n.symm⟩
  have h2m : ¬ 2 ∣ m := fun h => h2q1 (h.trans hmq1)
  have hmc2 : Nat.Coprime m 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).symm
  have hmc5 : Nat.Coprime m 5 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5m).symm
  have hmc10 : Nat.Coprime m 10 := by
    have hc := Nat.Coprime.mul_right hmc2 hmc5
    rwa [show (2 : ℕ) * 5 = 10 from rfl] at hc
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hmc10; norm_num at hmc10
    · exact h
  haveI : NeZero m := ⟨hmpos.ne'⟩
  set z := max a b with hzdef
  set R := 2 ^ a * 5 ^ b with hRdef
  have hnm : n = R * m := by rw [← hq1n, ← hmq]; ring
  have hmn : m ∣ n := ⟨R, by rw [hnm, mul_comm]⟩
  have hmle : m ≤ n := Nat.le_of_dvd (by omega) hmn
  have hRc : Nat.Coprime R m :=
    (Nat.Coprime.mul_right (Nat.Coprime.pow_right a hmc2)
      (Nat.Coprime.pow_right b hmc5)).symm
  have hR10 : R ∣ 10 ^ z := by
    have h25 : Nat.Coprime (2 ^ a) (5 ^ b) :=
      Nat.Coprime.pow_left a
        (Nat.Coprime.pow_right b (by norm_num : Nat.Coprime 2 5))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h25
      ((pow_dvd_pow_of_dvd (by norm_num : (2 : ℕ) ∣ 10) a).trans
        (pow_dvd_pow 10 (le_max_left a b)))
      ((pow_dvd_pow_of_dvd (by norm_num : (5 : ℕ) ∣ 10) b).trans
        (pow_dvd_pow 10 (le_max_right a b)))
  have h2zn : 2 ^ z ≤ n := by
    have h2an : 2 ^ a ≤ n :=
      Nat.le_of_dvd (by omega)
        (pow_padicValNat_dvd (p := 2) (n := n))
    have h2bn : 2 ^ b ≤ n := by
      have h5b : 5 ^ b ≤ n := Nat.le_of_dvd (by omega)
        ((pow_padicValNat_dvd (p := 5) (n := q1)).trans hq1n')
      exact le_trans (Nat.pow_le_pow_left (by norm_num) b) h5b
    rcases le_total a b with h | h
    · rw [max_eq_right h] at hzdef
      rw [hzdef]; exact h2bn
    · rw [max_eq_left h] at hzdef
      rw [hzdef]; exact h2an
  have hz16 : z ≤ n / 16 := by
    by_cases h7 : z ≤ 8
    · have h8 : 8 ≤ n / 16 := by omega
      omega
    · push_neg at h7
      have h16z : 16 * z ≤ 2 ^ z := by
        have hge : z - 7 ≤ 2 ^ (z - 8) := by
          have h : z - 8 < 2 ^ (z - 8) := Nat.lt_two_pow_self
          omega
        calc 16 * z ≤ 256 * (z - 7) := by omega
          _ = 2 ^ 8 * (z - 7) := by norm_num
          _ ≤ 2 ^ 8 * 2 ^ (z - 8) :=
              Nat.mul_le_mul (le_refl _) hge
          _ = 2 ^ z := by rw [← pow_add]; congr 1; omega
      have hz' : z ≤ 2 ^ z / 16 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        calc z * 16 = 16 * z := by ring
          _ ≤ 2 ^ z := h16z
      exact le_trans hz' (Nat.div_le_div_right h2zn)
  -- paramètres de la construction
  set LA := max (3 * (m / 27 + 1) + 4) ((z + 8) / 4) with hLAdef
  set J := n - LA with hJdef
  set T := J - z with hTdef
  set s_B := n - 5 * LA with hsBdef
  set F := T - s_B with hFdef
  set G := F - 3 with hGdef
  set p := (s_B + 2) / 3 with hpdef
  -- faits arithmétiques
  have hLAge1 : 3 * (m / 27 + 1) + 4 ≤ LA := le_max_left _ _
  have hLAge2 : (z + 8) / 4 ≤ LA := le_max_right _ _
  have hLAle : LA ≤ n / 9 + 7 := by
    apply max_le
    · have hd : m / 27 ≤ n / 27 := Nat.div_le_div_right hmle
      have h39 : 3 * (n / 27) ≤ n / 9 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        calc 3 * (n / 27) * 9 = (n / 27) * 27 := by ring
          _ ≤ n := Nat.div_mul_le_self n 27
      omega
    · apply le_trans (Nat.div_le_div_right
        (show z + 8 ≤ n / 16 + 8 by omega))
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      omega
  have hLA5 : 5 * LA ≤ n - 3 := by omega
  have hLAn : LA ≤ n := by omega
  have hsBn : s_B + 5 * LA = n := by omega
  have hzJ : z ≤ J := by omega
  have hzT : z + T = J := by omega
  have hJn : J + LA = n := by omega
  have hsBT : s_B ≤ T := by omega
  have hTeq : T = F + s_B := by omega
  have hTge : 1 ≤ T := by omega
  have h9sB : 4 * n ≤ 9 * s_B + 315 := by omega
  have hFge : 5 ≤ F := by omega
  have hG3p : G + 3 * p ≤ T - 1 := by omega
  have h3p : s_B ≤ 3 * p := by omega
  have h4n : 4 * n ≤ 27 * p + 315 := by omega
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    omega
  have hcub : 27 * p + 315 ≤ 4 * p * p * p := by
    have h25 : 25 ≤ p * p := Nat.mul_le_mul hp5 hp5
    have h5 : p * 100 ≤ p * (4 * (p * p)) := by
      apply Nat.mul_le_mul_left
      omega
    calc 27 * p + 315 ≤ 100 * p := by omega
      _ = p * 100 := by ring
      _ ≤ p * (4 * (p * p)) := h5
      _ = 4 * p * p * p := by ring
  have hpn : n ≤ p * (p * p) := by
    have h4 : 4 * n ≤ 4 * (p * (p * p)) := by
      calc 4 * n ≤ 27 * p + 315 := h4n
        _ ≤ 4 * p * p * p := hcub
        _ = 4 * (p * (p * p)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
  -- la famille d'indices
  set X := Finset.Ico G (G + p) with hXdef
  set Y := Finset.Ico (G + p) (G + 2 * p) with hYdef
  set W := Finset.Ico (G + 2 * p) (G + 3 * p) with hWdef
  set fam := (X ×ˢ Y) ×ˢ W with hfamdef
  -- bornes d'un triplet
  have hbnd : ∀ x y w, (⟨⟨x, y⟩, w⟩ : (ℕ × ℕ) × ℕ) ∈ fam →
      G ≤ x ∧ x < G + p ∧ G + p ≤ y ∧ y < G + 2 * p ∧
      G + 2 * p ≤ w ∧ w < G + 3 * p := by
    intro x y w ht
    rw [hfamdef] at ht
    simp only [Finset.mem_product] at ht
    obtain ⟨⟨hx, hy⟩, hw⟩ := ht
    rw [hXdef] at hx
    rw [hYdef] at hy
    rw [hWdef] at hw
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_Ico.mp hy
    obtain ⟨hw1, hw2⟩ := Finset.mem_Ico.mp hw
    exact ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩
  have hOcard : ∀ t ∈ fam, (Oset G t).card = F := by
    rintro ⟨⟨x, y⟩, w⟩ ht
    obtain ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩ := hbnd _ _ _ ht
    have hdj : Disjoint (Finset.range G)
        ({x, y, w} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro e he hmem'
      rw [Finset.mem_range] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with rfl | rfl | rfl <;> omega
    have h3 : ({x, y, w} : Finset ℕ).card = 3 := by
      have hxy : x ≠ y := by omega
      have hxw : x ≠ w := by omega
      have hyw : y ≠ w := by omega
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]),
        Finset.card_insert_of_notMem (by simp [hyw]),
        Finset.card_singleton]
    have hO : Oset G (⟨x, y⟩, w) = Finset.range G ∪ {x, y, w} := rfl
    rw [hO, Finset.card_union_of_disjoint hdj, h3,
      Finset.card_range]
    omega
  have hOsub : ∀ t ∈ fam, Oset G t ⊆ Finset.range T := by
    rintro ⟨⟨x, y⟩, w⟩ ht
    obtain ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩ := hbnd _ _ _ ht
    have hO : Oset G (⟨x, y⟩, w) = Finset.range G ∪ {x, y, w} := rfl
    rw [hO]
    apply Finset.union_subset
    · intro e he
      rw [Finset.mem_range] at he ⊢
      omega
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        rw [Finset.mem_range] <;> omega
  have hIcard : ∀ t ∈ fam, (Iset T G t).card = s_B := by
    intro t ht
    have : Iset T G t = Finset.range T \ Oset G t := rfl
    rw [this, Finset.card_sdiff_of_subset (hOsub t ht),
      Finset.card_range, hOcard t ht]
    omega
  have hTmem : ∀ t ∈ fam, T - 1 ∈ Iset T G t := by
    rintro ⟨⟨x, y⟩, w⟩ ht
    obtain ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩ := hbnd _ _ _ ht
    have hI : Iset T G (⟨x, y⟩, w)
        = Finset.range T \ Oset G (⟨x, y⟩, w) := rfl
    rw [hI, Finset.mem_sdiff]
    constructor
    · rw [Finset.mem_range]; omega
    · intro hO
      have hO' : T - 1 ∈ Finset.range G ∪ ({x, y, w} : Finset ℕ) :=
        hO
      rw [Finset.mem_union] at hO'
      rcases hO' with hO' | hO'
      · rw [Finset.mem_range] at hO'
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hO'
        rcases hO' with h | h | h <;> omega
  have hIsub : ∀ t ∈ fam, Iset T G t ⊆ Finset.range T := by
    intro t ht
    have : Iset T G t = Finset.range T \ Oset G t := rfl
    rw [this]; exact Finset.sdiff_subset
  have hOinv : ∀ t ∈ fam,
      Finset.range T \ Iset T G t = Oset G t := by
    intro t ht
    have : Iset T G t = Finset.range T \ Oset G t := rfl
    rw [this]
    exact Finset.sdiff_sdiff_eq_self (hOsub t ht)
  have htri : ∀ x y w, (⟨⟨x, y⟩, w⟩ : (ℕ × ℕ) × ℕ) ∈ fam →
      Oset G ((x, y), w) \ Finset.range G
        = ({x, y, w} : Finset ℕ) := by
    intro x y w ht
    obtain ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩ := hbnd _ _ _ ht
    have hO : Oset G ((x, y), w) \ Finset.range G
        = (Finset.range G ∪ {x, y, w}) \ Finset.range G := rfl
    rw [hO]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_lt]
    constructor
    · rintro ⟨hmem'', hge⟩
      rcases hmem'' with hlt | he | he | he
      · omega
      · subst he; exact Or.inl rfl
      · subst he; exact Or.inr (Or.inl rfl)
      · subst he; exact Or.inr (Or.inr rfl)
    · rintro (he | he | he)
      · subst he
        exact ⟨Or.inr (Or.inl rfl), by omega⟩
      · subst he
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
      · subst he
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
  have hBsig : ∀ t ∈ fam, (Nat.digits 10 (Bf z T G t)).sum
      = s_B := by
    intro t ht
    exact witLo_sigma (hTmem t ht) (hIsub t ht) (hIcard t ht)
  have hBdigits : ∀ t ∈ fam, Nat.digits 10 (Bf z T G t)
      = List.replicate z 0 ++ indList T (Iset T G t) := by
    intro t ht
    exact witLo_digits (hTmem t ht) (hIsub t ht)
  have hBlt : ∀ t ∈ fam, Bf z T G t < 10 ^ J := by
    intro t ht
    calc Bf z T G t < 10 ^ (Nat.digits 10 (Bf z T G t)).length :=
          Nat.lt_base_pow_length_digits (by norm_num)
      _ = 10 ^ J := by
          rw [hBdigits t ht, List.length_append,
            List.length_replicate, indList_length, hzT]
  -- le solveur de fibre par triplet (total, pour pouvoir faire
  -- un choix global ; la conclusion résiduelle n'est garantie
  -- que pour t ∈ fam)
  have hmem : ∀ t ∈ fam, ∃ u : ℕ → ℕ,
      (∀ e < LA, u e ≤ 8) ∧
      ((List.range LA).map u).sum = 4 * LA ∧
      ((fibre u LA : ZMod m) * (10 : ZMod m) ^ J
        + (Bf z T G t : ZMod m) = 0) := by
    intro t ht
    exact reach_fibre hmc10 hLAge1
      (dvd_trans (Nat.gcd_dvd_right 9 m) hmn) (hBsig t ht) hsBn
  have hmemT : ∀ t : (ℕ × ℕ) × ℕ, ∃ u : ℕ → ℕ,
      (∀ e < LA, u e ≤ 8) ∧
      ((List.range LA).map u).sum = 4 * LA ∧
      (t ∈ fam → (fibre u LA : ZMod m) * (10 : ZMod m) ^ J
        + (Bf z T G t : ZMod m) = 0) := by
    intro t
    by_cases ht : t ∈ fam
    · obtain ⟨u, h1, h2, h3⟩ := hmem t ht
      exact ⟨u, h1, h2, fun _ => h3⟩
    · refine ⟨fun _ => 4, fun e he => ?_, ?_, fun h => absurd h ht⟩
      · exact Nat.le_of_lt (by norm_num)
      · simp only [List.map_const', List.sum_replicate,
          List.length_range, smul_eq_mul]
        omega
  set uf : (ℕ × ℕ) × ℕ → ℕ → ℕ :=
    fun t => Classical.choose (hmemT t) with hufdef
  have huf8 : ∀ t, ∀ e < LA, uf t e ≤ 8 :=
    fun t => (Classical.choose_spec (hmemT t)).1
  have hufK : ∀ t, ((List.range LA).map (uf t)).sum = 4 * LA :=
    fun t => (Classical.choose_spec (hmemT t)).2.1
  have hufres : ∀ t ∈ fam, (fibre (uf t) LA : ZMod m)
      * (10 : ZMod m) ^ J + (Bf z T G t : ZMod m) = 0 :=
    fun t ht => (Classical.choose_spec (hmemT t)).2.2 ht
  -- l'ensemble des témoins
  set s := fam.image (fun t => witN z T LA (Iset T G t) (uf t))
      with hsdef
  -- les témoins sont deux à deux distincts
  have hmodB : ∀ t ∈ fam,
      witN z T LA (Iset T G t) (uf t) % 10 ^ J = Bf z T G t := by
    intro t ht
    rw [witN_val (Iset T G t) (uf t) hzT, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hBlt t ht)
  have hinj : Set.InjOn
      (fun t => witN z T LA (Iset T G t) (uf t)) fam := by
    rintro t₁ h1 t₂ h2 heq
    have h1' : t₁ ∈ fam := Finset.mem_coe.mp h1
    have h2' : t₂ ∈ fam := Finset.mem_coe.mp h2
    have heq' : witN z T LA (Iset T G t₁) (uf t₁)
        = witN z T LA (Iset T G t₂) (uf t₂) := heq
    -- B₁ = B₂ via mod 10^J
    have hB12 : Bf z T G t₁ = Bf z T G t₂ := by
      have e1 := hmodB t₁ h1'
      have e2 := hmodB t₂ h2'
      rw [← e1, heq', e2]
    -- indList injective -> I₁ = I₂
    have hI12 : Iset T G t₁ = Iset T G t₂ := by
      apply indList_inj (hIsub t₁ h1') (hIsub t₂ h2')
      have hd : Nat.digits 10 (Bf z T G t₁)
          = Nat.digits 10 (Bf z T G t₂) := by rw [hB12]
      rw [hBdigits t₁ h1', hBdigits t₂ h2'] at hd
      exact (List.append_right_inj _).mp hd
    -- O₁ = O₂ par involution du sdiff
    have hO12 : Oset G t₁ = Oset G t₂ := by
      rw [← hOinv t₁ h1', ← hOinv t₂ h2', hI12]
    -- {x,y,w}₁ = {x,y,w}₂
    rcases t₁ with ⟨⟨x₁, y₁⟩, w₁⟩
    rcases t₂ with ⟨⟨x₂, y₂⟩, w₂⟩
    obtain ⟨hx1, hx2, hy1, hy2, hw1, hw2⟩ := hbnd _ _ _ h1'
    obtain ⟨kx1, kx2, ky1, ky2, kw1, kw2⟩ := hbnd _ _ _ h2'
    have hset : ({x₁, y₁, w₁} : Finset ℕ)
        = {x₂, y₂, w₂} := by
      have e1 := htri _ _ _ h1'
      have e2 := htri _ _ _ h2'
      rw [hO12] at e1
      rw [e1] at e2
      exact e2
    -- x₁ = x₂ : seul élément du premier intervalle
    have ex : x₁ ∈ ({x₂, y₂, w₂} : Finset ℕ) := by
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ex
    have hx : x₁ = x₂ := by
      rcases ex with h | h | h
      · exact h
      · exfalso; omega
      · exfalso; omega
    have ey : y₁ ∈ ({x₂, y₂, w₂} : Finset ℕ) := by
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ey
    have hy : y₁ = y₂ := by
      rcases ey with h | h | h
      · exfalso; omega
      · exact h
      · exfalso; omega
    have ew : w₁ ∈ ({x₂, y₂, w₂} : Finset ℕ) := by
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ew
    have hw : w₁ = w₂ := by
      rcases ew with h | h | h
      · exfalso; omega
      · exfalso; omega
      · exact h
    exact Prod.ext (Prod.ext hx hy) hw
  have hcard : s.card = p * (p * p) := by
    have e1 : G + p - G = p := by omega
    have e2 : G + 2 * p - (G + p) = p := by omega
    have e3 : G + 3 * p - (G + 2 * p) = p := by omega
    rw [hsdef, Finset.card_image_of_injOn hinj, hfamdef,
      Finset.card_product, Finset.card_product, hXdef, hYdef,
      hWdef, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico, e1, e2, e3]
    ring
  refine ⟨s, ?_, ?_⟩
  · rw [hcard]; exact hpn
  · -- chaque témoin est valide
    intro N hN
    rw [Finset.mem_image] at hN
    obtain ⟨t, ht, rfl⟩ := hN
    -- valeur de N
    have hNval : witN z T LA (Iset T G t) (uf t)
        = Bf z T G t + 10 ^ J * fibre (uf t) LA :=
      witN_val (Iset T G t) (uf t) hzT
    -- chiffres
    have hNdig : Nat.digits 10 (witN z T LA (Iset T G t) (uf t))
        = (List.replicate z 0 ++ indList T (Iset T G t))
          ++ (List.range LA).map fun e => 1 + uf t e :=
      witN_digits (huf8 t) (hIsub t ht) (hTmem t ht)
    -- divisibilité
    have hNm : m ∣ witN z T LA (Iset T G t) (uf t) := by
      have hzz : ((witN z T LA (Iset T G t) (uf t) : ℕ) : ZMod m)
          = 0 := by
        rw [hNval]
        push_cast
        linear_combination hufres t ht
      exact (CharP.cast_eq_zero_iff (ZMod m) m _).mp hzz
    have hNR : R ∣ witN z T LA (Iset T G t) (uf t) := by
      rw [hNval]
      apply dvd_add
      · have h10zB : (10 : ℕ) ^ z ∣ Bf z T G t := by
          have e : witLo z T (Iset T G t)
              = 10 ^ z * Nat.ofDigits 10 (indList T (Iset T G t)) :=
            witLo_val z T (Iset T G t)
          exact ⟨Nat.ofDigits 10 (indList T (Iset T G t)), e⟩
        exact hR10.trans h10zB
      · exact hR10.trans
          ((pow_dvd_pow 10 hzJ).trans (dvd_mul_right _ _))
    refine ⟨?_, ?_, ?_⟩
    · rw [hnm]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hRc hNR hNm
    · -- longueur = z + T + LA = n
      rw [hNdig, List.length_append, List.length_append,
        List.length_replicate, indList_length, List.length_map,
        List.length_range]
      omega
    · -- somme = s_B + LA + 4LA = n
      rw [hNdig, List.sum_append, List.sum_append]
      have hmapsum :
          ((List.range LA).map fun e => 1 + uf t e).sum
            = LA + 4 * LA := by
        have hfd := fibre_digits (uf t) LA (huf8 t)
        have hfs := fibre_sigma (uf t) LA (huf8 t)
        rw [hufK t] at hfs
        have e : ((List.range LA).map fun e => 1 + uf t e).sum
            = sigma10 (fibre (uf t) LA) := by
          rw [← hfd]; rfl
        rw [e, hfs]
      rw [hmapsum, indList_sum (hIsub t ht), hIcard t ht]
      simp
      omega


end A084029

namespace A084030Compact

/-- A short code combines the leading digit with the final `w` digits. -/
private def inflate (n w code : ℕ) : ℕ := code % 10 ^ w + 10 ^ (n - 1) * (code / 10 ^ w)

private def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => v % 10 + digitSum k (v / 10)

private theorem digitSum_eq (k v : ℕ) (h : v < 10 ^ k) :
    digitSum k v = (Nat.digits 10 v).sum := by
  induction k generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    subst v
    rfl
  | succ k ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [digitSum, ih 0 (by positivity)]
    · have hdiv : v / 10 < 10 ^ k := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by
        simpa only [pow_succ] using h)
      rw [Nat.digits_def' (by norm_num) hv, List.sum_cons, digitSum, ih _ hdiv]

private theorem digit_length_le (v w : ℕ) (h : v < 10 ^ w) : (Nat.digits 10 v).length ≤ w := by
  by_cases hv : v = 0
  · simp [hv]
  by_contra! hw
  have hpow : (10 : ℕ) ^ (w + 1) ≤ 10 ^ (Nat.digits 10 v).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : 10 * v < (10 : ℕ) ^ (w + 1) := by rw [pow_succ, mul_comm]; omega
  exact (not_lt_of_ge (hpow.trans (Nat.base_pow_length_digits_le 10 v (by norm_num) hv))) hlt

private theorem padded_digits (v a k : ℕ) (hv : v < 10 ^ k) (ha : 0 < a) (ha10 : a < 10) :
    Nat.digits 10 (v + 10 ^ k * a) =
      Nat.digits 10 v ++ List.replicate (k - (Nat.digits 10 v).length) 0 ++ [a] := by
  have hlen := digit_length_le v k hv
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := v) (m := a)
    (k := k - (Nat.digits 10 v).length) (by norm_num) ha
  rw [Nat.add_sub_of_le hlen, Nat.digits_of_lt 10 a ha.ne' ha10] at h
  exact h.symm

private theorem inflate_properties {n w code : ℕ} (hw : w < n)
    (hlo : 10 ^ w ≤ code) (hhi : code < 10 ^ (w + 1)) :
    (Nat.digits 10 (inflate n w code)).length = n ∧
      (Nat.digits 10 (inflate n w code)).sum = digitSum (w + 1) code := by
  let a := code / 10 ^ w
  let v := code % 10 ^ w
  have hw' : w ≤ n - 1 := by omega
  have hv : v < 10 ^ w := Nat.mod_lt _ (by positivity)
  have hV : v < 10 ^ (n - 1) := hv.trans_le (Nat.pow_le_pow_right (by norm_num) hw')
  have ha : 0 < a := Nat.div_pos hlo (by positivity)
  have ha10 : a < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ, mul_comm] using hhi)
  have hdg := padded_digits v a (n - 1) hV ha ha10
  have hp := padded_digits v a w hv ha ha10
  have hcode : code = v + 10 ^ w * a := (Nat.mod_add_div _ _).symm
  rw [← hcode] at hp
  rw [digitSum_eq _ _ hhi]
  change (Nat.digits 10 (v + 10 ^ (n - 1) * a)).length = n ∧
    (Nat.digits 10 (v + 10 ^ (n - 1) * a)).sum = (Nat.digits 10 code).sum
  rw [hdg, hp]
  simp [List.sum_append, List.sum_replicate]
  have hdlen := digit_length_le v (n - 1) hV
  omega

private theorem inflate_injective {n w : ℕ} (hw : w < n) : Function.Injective (inflate n w) := by
  let P := (10 : ℕ) ^ (n - 1)
  let Q := (10 : ℕ) ^ w
  have hQP : Q ≤ P := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ : 0 < Q := by positivity
  have hP : 0 < P := hQ.trans_le hQP
  have hmod (u : ℕ) : inflate n w u % P = u % Q := by
    change (u % Q + P * (u / Q)) % P = u % Q
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((Nat.mod_lt u hQ).trans_le hQP)]
  have hdiv (u : ℕ) : inflate n w u / P = u / Q := by
    change (u % Q + P * (u / Q)) / P = u / Q
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt ((Nat.mod_lt u hQ).trans_le hQP), zero_add]
  intro u v h
  have hm := (hmod u).symm.trans (congrArg (· % P) h) |>.trans (hmod v)
  have hd := (hdiv u).symm.trans (congrArg (· / P) h) |>.trans (hdiv v)
  calc
    u = u % Q + Q * (u / Q) := (Nat.mod_add_div _ _).symm
    _ = v % Q + Q * (v / Q) := by rw [hm, hd]
    _ = v := Nat.mod_add_div _ _

private def codeOK (n w u : ℕ) : Bool :=
  decide (10 ^ w ≤ u) && decide (u < 10 ^ (w + 1)) &&
    (digitSum (w + 1) u == n) && (inflate n w u % n == 0)

private def rowOK (n : ℕ) (row : ℕ × List ℕ) : Bool :=
  decide (row.1 < n) && decide (n ≤ row.2.length) && decide row.2.SortedLT && row.2.all (codeOK n row.1)

private theorem row_sound {n : ℕ} {row : ℕ × List ℕ} (h : rowOK n row = true) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s,
      n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n := by
  rcases row with ⟨w, codes⟩
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hlen⟩, hsort⟩, hcodes⟩ := h
  let L := codes.map (inflate n w)
  have hnodup : L.Nodup := hsort.nodup.map (inflate_injective hw)
  refine ⟨L.toFinset, ?_, ?_⟩
  · rwa [List.toFinset_card_of_nodup hnodup, List.length_map]
  · intro N hN
    rw [List.mem_toFinset, List.mem_map] at hN
    obtain ⟨u, hu, rfl⟩ := hN
    specialize hcodes _ hu
    simp only [codeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcodes
    obtain ⟨⟨⟨hlo, hhi⟩, hsum⟩, hdiv⟩ := hcodes
    have hp := inflate_properties hw hlo hhi
    exact ⟨Nat.dvd_of_mod_eq_zero hdiv, hp.1, hp.2.trans hsum⟩


/-- Leading digits and short suffixes for the small rows. -/
private def compactTable : ℕ → ℕ × List ℕ
  | 3 => (1, [12, 21, 30])
  | 4 => (3, [1012, 1120, 1300, 2020])
  | 5 => (2, [140, 230, 320, 410, 500])
  | 6 => (2, [114, 132, 150, 204, 222, 240])
  | 7 => (1, [16, 25, 34, 43, 52, 61, 70])
  | 8 => (3, [
      1016, 1160, 1232, 1304, 1520, 2024, 2240, 2312])
  | 9 => (1, [
      18, 27, 36, 45, 54, 63, 72, 81, 90])
  | 10 => (3, [
      1090, 1180, 1270, 1360, 1450, 1540, 1630, 1720, 1810, 1900])
  | 11 => (3, [
      1109, 1208, 1307, 1406, 1505, 1604, 1703, 1802, 1901, 2009, 2108])
  | 12 => (2, [
      156, 192, 228, 264, 336, 372, 408, 444, 480, 516, 552, 624])
  | 13 => (3, [
      1129, 1246, 1363, 1480, 1714, 1831, 2128, 2245, 2362, 2713, 2830, 3127, 3244])
  | 14 => (3, [
      1256, 1382, 1508, 1634, 1760, 2246, 2372, 2624, 2750, 3236, 3362, 3614, 3740, 4226])
  | 15 => (3, [
      1095, 1185, 1275, 1365, 1455, 1545, 1590, 1635, 1680, 1725, 1770, 1815, 1860, 1905, 1950])
  | 16 => (3, [
      1096, 1384, 1528, 1672, 1816, 1960, 2176, 2464, 2608, 2752, 3256, 3544, 3832, 4048, 4192, 4336])
  | 17 => (3, [
      1169, 1475, 1628, 1781, 1934, 2168, 2474, 2627, 2780, 2933, 3167, 3473, 3626, 3932, 4166, 4319,
      4472])
  | 18 => (2, [
      198, 288, 378, 396, 468, 486, 558, 576, 594, 648, 666, 684, 738, 756, 774, 792, 828, 846])
  | 19 => (3, [
      1189, 1873, 2188, 2359, 2872, 3187, 3358, 3529, 3871, 4186, 4357, 4528, 4870, 5185, 5356, 5527,
      6184, 6355, 6526])
  | 20 => (4, [
      12980, 13880, 14780, 14960, 15680, 15860, 16580, 16760, 16940, 17480, 17660, 17840, 18380, 18560,
      18740, 18920, 19280, 19460, 19640, 19820])
  | 21 => (3, [
      1299, 1488, 1677, 1866, 1929, 1992, 2199, 2388, 2577, 2766, 2829, 2892, 2955, 3099, 3288, 3477,
      3666, 3729, 3792, 3855, 3918])
  | 22 => (3, [
      2398, 2596, 2794, 2992, 3388, 3586, 3784, 3982, 4378, 4576, 4774, 4972, 5368, 5566, 5764, 5962,
      6358, 6556, 6754, 6952, 7348, 7546])
  | 23 => (4, [
      11678, 11885, 12299, 13748, 13955, 14369, 14576, 14783, 14990, 15197, 15818, 16439, 16646, 16853,
      17267, 17474, 17681, 18095, 18509, 18716, 18923, 19337, 19544])
  | 24 => (3, [
      1896, 1968, 2688, 2976, 3696, 3768, 3984, 4488, 4776, 4848, 4992, 5496, 5568, 5784, 5856, 5928,
      6288, 6576, 6648, 6792, 6864, 6936, 7296, 7368])
  | 25 => (4, [
      13975, 14875, 15775, 16675, 17575, 18475, 18925, 19375, 19825, 22975, 23875, 24775, 25675, 26575,
      27475, 27925, 28375, 28825, 29275, 29725, 29950, 31975, 32875, 33775, 34675])
  | 26 => (4, [
      11888, 13994, 14696, 15398, 15866, 16568, 17738, 17972, 18674, 18908, 19376, 19844, 21878, 23984,
      24686, 25388, 25856, 26558, 26792, 27494, 27728, 27962, 28196, 28664, 29366, 29834])
  | 27 => (3, [
      1899, 2799, 2988, 3699, 3888, 3969, 3996, 4599, 4788, 4869, 4896, 4977, 5499, 5688, 5769, 5796,
      5877, 5958, 5985, 6399, 6588, 6669, 6696, 6777, 6858, 6885, 6939])
  | 28 => (4, [
      16588, 17596, 17848, 18856, 19864, 25588, 26596, 26848, 27856, 28864, 29368, 29872, 34588, 35596,
      35848, 36856, 37864, 38368, 38872, 39376, 39628, 39880, 43588, 44596, 44848, 45856, 46864, 47368])
  | 29 => (4, [
      12899, 14987, 17597, 17858, 19685, 19946, 22898, 24986, 25769, 27596, 27857, 28379, 29684, 29945,
      32897, 34985, 35768, 37595, 37856, 38378, 38639, 39683, 39944, 42896, 43679, 44984, 45767, 46289,
      47594])
  | 30 => (4, [
      39990, 48990, 49890, 49980, 57990, 58890, 58980, 59790, 59880, 59970, 66990, 67890, 67980, 68790,
      68880, 68970, 69690, 69780, 69870, 69960, 75990, 76890, 76980, 77790, 77880, 77970, 78690, 78780,
      78870, 78960])
  | 31 => (4, [
      15889, 18679, 18958, 19795, 25888, 28399, 28678, 28957, 29794, 35887, 38398, 38677, 38956, 39793,
      45886, 47839, 48397, 48676, 48955, 49792, 51979, 54769, 55885, 57559, 57838, 58396, 58675, 58954,
      59791, 61699, 61978])
  | 32 => (4, [
      18896, 27968, 29696, 29984, 35888, 38768, 46688, 46976, 48992, 49568, 49856, 54896, 57488, 57776,
      58928, 59792, 63968, 65696, 65984, 66848, 68288, 68576, 68864, 69728, 71888, 74768, 76496, 76784,
      77648, 77936, 79088, 79376])
  | 33 => (4, [
      42999, 43989, 44979, 45969, 46959, 47949, 48939, 49929, 52899, 52998, 53889, 53988, 54879, 54978,
      55869, 55968, 56859, 56958, 57849, 57948, 58839, 58938, 59829, 59928, 62799, 62898, 62997, 63789,
      63888, 63987, 64779, 64878, 64977])
  | 34 => (5, [
      108898, 118996, 128788, 137968, 138886, 139498, 148678, 148984, 149596, 154798, 157858, 158776,
      159388, 159694, 163978, 164896, 167956, 168568, 168874, 169486, 169792, 174688, 174994, 177748,
      178666, 178972, 179278, 179584, 179890, 183868, 184786, 185398, 186928, 187846])
  | 35 => (5, [
      147995, 149885, 159965, 166895, 168785, 176975, 178865, 179495, 185795, 187685, 188945, 189575,
      189890, 193985, 195875, 197765, 198395, 199655, 199970, 237995, 239885, 249965, 256895, 258785,
      266975, 268865, 269495, 275795, 277685, 278945, 279575, 279890, 283985, 285875, 287765])
  | 36 => (4, [
      29988, 38988, 39888, 39996, 47988, 48888, 48996, 49788, 49896, 49968, 56988, 57888, 57996, 58788,
      58896, 58968, 59688, 59796, 59868, 59976, 65988, 66888, 66996, 67788, 67896, 67968, 68688, 68796,
      68868, 68976, 69588, 69696, 69768, 69876, 69948, 69984])
  | 37 => (5, [
      136999, 137998, 138997, 139996, 146989, 147988, 148987, 149986, 156979, 157978, 158977, 159976,
      166969, 167968, 168967, 169966, 176959, 177958, 178957, 179956, 186949, 187948, 188947, 189946,
      196939, 197938, 198937, 199936, 235999, 236998, 237997, 238996, 239995, 245989, 246988, 247987,
      248986])
  | 38 => (5, [
      159878, 169796, 176978, 178688, 186896, 188948, 189974, 195788, 197498, 198866, 199892, 247898,
      259868, 264998, 269786, 276968, 277994, 278678, 286886, 288596, 288938, 289964, 295778, 297488,
      298856, 299198, 299882, 338996, 347888, 349598, 359858, 364988, 366698, 369776, 376958, 377984,
      378668, 379694])
  | 39 => (5, [
      149898, 167799, 168969, 169788, 175989, 177978, 178797, 179499, 179967, 184998, 186987, 187689,
      188859, 188976, 189678, 189795, 195879, 195996, 196698, 197868, 197985, 198687, 199389, 199857,
      199974, 248979, 249798, 255999, 257988, 259977, 266997, 267699, 268869, 268986, 269688, 275889,
      277878, 277995, 278697])
  | 40 => (6, [
      1599880, 1689880, 1698880, 1699960, 1779880, 1788880, 1789960, 1797880, 1798960, 1799680, 1869880,
      1878880, 1879960, 1887880, 1888960, 1889680, 1896880, 1897960, 1898680, 1899760, 1959880, 1968880,
      1969960, 1977880, 1978960, 1979680, 1986880, 1987960, 1988680, 1989760, 1995880, 1996960, 1997680,
      1998760, 1999480, 1999840, 2499880, 2589880, 2598880, 2599960])
  | 41 => (5, [
      177899, 188969, 277898, 288599, 288968, 295979, 299669, 369779, 377897, 388598, 388967, 395978,
      399299, 399668, 439889, 469778, 476789, 477896, 487859, 488597, 488966, 495977, 498929, 499298,
      499667, 509999, 539888, 546899, 557969, 569777, 576788, 577895, 583799, 587489, 587858, 588596,
      588965, 594869, 595976, 598559, 598928])
  | 42 => (5, [
      189798, 197988, 198996, 199878, 277998, 279888, 289968, 296898, 298788, 299796, 359898, 369978,
      378798, 386988, 387996, 388878, 389886, 397698, 398958, 399588, 399966, 449988, 466998, 468888,
      469896, 478968, 479598, 479976, 485898, 487788, 488796, 489678, 495978, 496986, 497868, 497994,
      498498, 498876, 499758, 499884, 529998, 548898])
  | 43 => (5, [
      199888, 278989, 299887, 378988, 387889, 399499, 399886, 469699, 478987, 487888, 496789, 499498,
      499885, 539899, 566989, 569698, 578599, 578986, 587887, 596788, 597949, 599497, 599884, 639898,
      648799, 666988, 669697, 675889, 678598, 678985, 679759, 687499, 687886, 696787, 697948, 699496,
      699883, 718999, 739897, 748798, 749959, 757699, 766987])
  | 44 => (5, [
      479996, 489896, 499796, 559988, 569888, 578996, 579788, 588896, 589688, 598796, 599588, 599984,
      658988, 668888, 677996, 678788, 679976, 687896, 688688, 689876, 697796, 698588, 698984, 699776,
      757988, 759968, 767888, 769868, 776996, 777788, 778976, 779768, 786896, 787688, 788876, 789668,
      796796, 797588, 797984, 798776, 799568, 799964, 856988, 858968])
  | 45 => (5, [
      499995, 589995, 598995, 599895, 599985, 679995, 688995, 689895, 689985, 697995, 698895, 698985,
      699795, 699885, 699975, 769995, 778995, 779895, 779985, 787995, 788895, 788985, 789795, 789885,
      789975, 796995, 797895, 797985, 798795, 798885, 798975, 799695, 799785, 799875, 799965, 859995,
      868995, 869895, 869985, 877995, 878895, 878985, 879795, 879885, 879975])
  | 46 => (6, [
      1199998, 1489798, 1589986, 1669888, 1678996, 1696798, 1698868, 1699696, 1758898, 1779598, 1787878,
      1789948, 1796986, 1799884, 1849978, 1876888, 1878958, 1879786, 1885996, 1888894, 1897588, 1899658,
      1938988, 1959688, 1965898, 1967968, 1968796, 1979974, 1986598, 1988668, 1989496, 1994878, 1996948,
      1997776, 1999846, 2199988, 2288998, 2489788, 2495998, 2498896, 2578798, 2589976, 2599498, 2669878,
      2678986, 2696788])
  | 47 => (6, [
      1469999, 1579979, 1596899, 1686998, 1689959, 1697996, 1699688, 1778789, 1789787, 1796978, 1799939,
      1868888, 1879886, 1888769, 1892999, 1898498, 1899767, 1947989, 1958987, 1969985, 1977599, 1978868,
      1988597, 1989866, 1995788, 1998749, 1999595, 2379899, 2469998, 2489879, 2579978, 2596898, 2599859,
      2675999, 2686997, 2688689, 2689958, 2697995, 2699687, 2778788, 2785979, 2789786, 2796977, 2798669,
      2799938, 2857889, 2868887])
  | 48 => (6, [
      1599888, 1689888, 1699968, 1779888, 1789968, 1797888, 1798896, 1869888, 1879968, 1887888, 1888896,
      1897968, 1898688, 1898976, 1899696, 1899984, 1959888, 1969968, 1977888, 1978896, 1987968, 1988688,
      1988976, 1989696, 1989984, 1995888, 1996896, 1998768, 1999488, 1999776, 2499888, 2589888, 2599968,
      2679888, 2689968, 2697888, 2698896, 2769888, 2779968, 2787888, 2788896, 2797968, 2798688, 2798976,
      2799696, 2799984, 2859888, 2869968])
  | 49 => (6, [
      1599997, 1697899, 1798888, 1869889, 1898995, 1899877, 1969996, 1979698, 1988959, 1996897, 1997779,
      1999984, 2579899, 2698969, 2795989, 2799958, 2878897, 2879779, 2888599, 2896978, 2949898, 2967979,
      2976799, 2979886, 2989588, 2993998, 2997967, 2998849, 3589789, 3677989, 3689896, 3699598, 3778978,
      3787798, 3849979, 3858799, 3875998, 3879967, 3888787, 3889669, 3898489, 3946999, 3959788, 3976987,
      3977869, 3986689, 3988894, 3989776, 3998596])
  | 50 => (7, [
      18999950, 19899950, 19989950, 19998950, 19999850, 27999950, 28899950, 28989950, 28998950, 28999850,
      29799950, 29889950, 29898950, 29899850, 29979950, 29988950, 29989850, 29997950, 29998850, 29999750,
      36999950, 37899950, 37989950, 37998950, 37999850, 38799950, 38889950, 38898950, 38899850, 38979950,
      38988950, 38989850, 38997950, 38998850, 38999750, 39699950, 39789950, 39798950, 39799850, 39879950,
      39888950, 39889850, 39897950, 39898850, 39899750, 39969950, 39978950, 39979850, 39987950, 39988850])
  | 51 => (6, [
      1797999, 1799988, 1889799, 1898979, 1899897, 1978998, 1996899, 1998888, 1999959, 2598999, 2699979,
      2779998, 2797899, 2799888, 2878989, 2889699, 2898879, 2899797, 2978898, 2979969, 2988996, 2996799,
      2998788, 2999859, 3399999, 3598899, 3679989, 3699879, 3779898, 3789996, 3797799, 3799788, 3858999,
      3878889, 3886998, 3888987, 3889599, 3898779, 3899697, 3959979, 3978798, 3979869, 3985989, 3987978,
      3988896, 3989967, 3996699, 3998688, 3998994, 3999759, 4399899])
  | 52 => (6, [
      2899888, 3699988, 3889996, 3898888, 3999976, 4698988, 4888996, 4897888, 4979788, 4998976, 5697988,
      5779888, 5887996, 5889868, 5896888, 5899696, 5969896, 5978788, 5997976, 5999848, 6579988, 6689968,
      6696988, 6699796, 6769996, 6778888, 6799948, 6879976, 6886996, 6888868, 6895888, 6898696, 6968896,
      6977788, 6989488, 6989956, 6996976, 6998848, 6999784, 7499896, 7578988, 7688968, 7695988, 7698796,
      7768996, 7777888, 7789588, 7798948, 7799884, 7859788, 7878976, 7885996])
  | 53 => (6, [
      2998889, 3799979, 3998888, 4799978, 4977899, 4996979, 4998887, 5697899, 5778989, 5799977, 5888699,
      5969789, 5977898, 5988869, 5996978, 5998886, 6498989, 6689789, 6697898, 6778988, 6789959, 6799499,
      6799976, 6888698, 6894899, 6899669, 6969788, 6975989, 6977897, 6988868, 6996977, 6998885, 6999839,
      7498988, 7689788, 7695989, 7697897, 7757999, 7778987, 7789958, 7799498, 7799975, 7886789, 7888697,
      7894898, 7899668, 7948799, 7967879, 7969787, 7975988, 7977896, 7986959, 7988867])
  | 54 => (6, [
      2989998, 2999988, 3889998, 3899988, 3989898, 3997998, 3999888, 3999996, 4789998, 4799988, 4889898,
      4897998, 4899888, 4899996, 4978998, 4988988, 4989798, 4997898, 4998978, 4999788, 4999896, 5689998,
      5699988, 5789898, 5797998, 5799888, 5799996, 5878998, 5888988, 5889798, 5897898, 5898978, 5899788,
      5899896, 5959998, 5969988, 5978898, 5979978, 5986998, 5988888, 5988996, 5989698, 5989968, 5996988,
      5997798, 5998878, 5998986, 5999688, 5999796, 5999958, 6589998, 6599988, 6689898, 6697998])
  | 55 => (7, [
      19499995, 19598995, 19599985, 19697995, 19698985, 19699975, 19796995, 19797985, 19798975, 19799965,
      19895995, 19896985, 19897975, 19898965, 19899955, 19994995, 19995985, 19996975, 19997965, 19998955,
      19999945, 28499995, 28598995, 28599985, 28697995, 28698985, 28699975, 28796995, 28797985, 28798975,
      28799965, 28895995, 28896985, 28897975, 28898965, 28899955, 28994995, 28995985, 28996975, 28997965,
      28998955, 28999945, 29489995, 29499895, 29588995, 29589985, 29598895, 29599885, 29687995, 29688985,
      29689975, 29697895, 29698885, 29699875, 29786995])
  | 56 => (7, [
      16799888, 16988888, 16989896, 16998968, 16999976, 17996888, 17997896, 18689888, 18699968, 18878888,
      18879896, 18888968, 18889976, 18979688, 18989768, 18999848, 19697888, 19698896, 19798688, 19799696,
      19886888, 19887896, 19896968, 19897976, 19898984, 19899488, 19899992, 19949888, 19959968, 19987688,
      19988696, 19997768, 19998776, 19999784, 24989888, 24999968, 25997888, 25998896, 26879888, 26889968,
      27698888, 27699896, 27799688, 27887888, 27888896, 27897968, 27898976, 27899984, 27988688, 27989696,
      27998768, 27999776, 28769888, 28779968, 28895888, 28896896])
  | 57 => (7, [
      13999989, 14999997, 15899799, 15979998, 15998979, 16788999, 16889889, 16899978, 16959999, 16988898,
      16998987, 17689998, 17797899, 17879979, 17889897, 17898789, 17899986, 17968899, 17978988, 17985999,
      17997798, 17997969, 17998995, 17999679, 18498999, 18599889, 18669999, 18698898, 18787989, 18789699,
      18799788, 18799959, 18869898, 18879987, 18886998, 18888879, 18898797, 18898968, 18899994, 18958989,
      18977799, 18978996, 18987888, 18989598, 18989769, 18994899, 18997977, 18999687, 18999858, 19399998,
      19589979, 19599897, 19678899, 19688988, 19695999, 19779789, 19787997])
  | 58 => (7, [
      15989998, 17899996, 17999698, 18599998, 18988888, 19797988, 19878898, 19899778, 19987996, 19998958,
      25989988, 26879998, 27897898, 27899986, 27999688, 28599988, 28789996, 28889698, 28967998, 28988878,
      28998796, 29489998, 29698798, 29797978, 29878888, 29899768, 29959798, 29985898, 29987986, 29998948,
      29999992, 34898998, 35989978, 35999896, 36699898, 36879988, 36986998, 37769998, 37897888, 37899976,
      37978798, 37999678, 38599978, 38787898, 38789986, 38889688, 38896996, 38967988, 38979994, 38988868,
      38996698, 38998786, 39489988, 39596998, 39679996, 39698788, 39779698, 39797968])
  | 59 => (7, [
      15899999, 18888998, 18979799, 18989888, 18999977, 19897898, 19988699, 19998788, 25899998, 26999699,
      27689999, 27997979, 28698899, 28799789, 28888997, 28979798, 28989887, 28999976, 29897897, 29898959,
      29967989, 29988698, 29998787, 29999849, 35899997, 36978989, 36999698, 37689998, 37886999, 37987889,
      37997978, 38698898, 38789699, 38799788, 38879969, 38888996, 38895899, 38948999, 38979797, 38989886,
      38996789, 38999975, 39479999, 39787979, 39798599, 39888869, 39897896, 39898958, 39899489, 39957899,
      39967988, 39988697, 39989759, 39998786, 39999848, 43989989, 44897999, 44998889, 45899996])
  | 60 => (8, [
      169999980, 178999980, 179899980, 179989980, 179998980, 179999880, 187999980, 188899980, 188989980,
      188998980, 188999880, 189799980, 189889980, 189898980, 189899880, 189979980, 189988980, 189989880,
      189997980, 189998880, 189999780, 189999960, 196999980, 197899980, 197989980, 197998980, 197999880,
      198799980, 198889980, 198898980, 198899880, 198979980, 198988980, 198989880, 198997980, 198998880,
      198999780, 198999960, 199699980, 199789980, 199798980, 199799880, 199879980, 199888980, 199889880,
      199897980, 199898880, 199899780, 199899960, 199969980, 199978980, 199979880, 199987980, 199988880,
      199989780, 199989960, 199996980, 199997880, 199998780, 199998960])
  | 61 => (7, [
      18899899, 19997899, 19998997, 27998989, 28899898, 29969899, 29997898, 29998996, 37998988, 38788999,
      38799979, 38898799, 38899897, 39886999, 39897979, 39969898, 39996799, 39997897, 39998995, 46899889,
      47997889, 47998987, 48788998, 48799978, 48898798, 48899896, 49589989, 49699789, 49858999, 49869979,
      49886998, 49897978, 49968799, 49969897, 49979779, 49996798, 49997896, 49998994, 54889999, 54999799,
      55987999, 55998979, 56899888, 57689899, 57799699, 57969889, 57997888, 57998986, 58787899, 58788997,
      58798879, 58799977, 58897699, 58898797, 58899895, 59589988, 59699788, 59858998, 59869978, 59885899,
      59886997])
  | 62 => (7, [
      38998898, 48998888, 49888898, 49989896, 57988898, 58797998, 58898996, 58998878, 58999994, 59888888,
      59969798, 59989886, 59997698, 66897998, 66998996, 67988888, 68599898, 68797988, 68878898, 68898986,
      68979896, 68998868, 68999984, 69687998, 69788996, 69799598, 69888878, 69889994, 69966998, 69969788,
      69989876, 69994898, 69997688, 74997998, 76699898, 76897988, 76978898, 76998986, 77787998, 77888996,
      77899598, 77988878, 77989994, 78599888, 78797978, 78878888, 78898976, 78959798, 78979886, 78987698,
      78998858, 78999974, 79489898, 79687988, 79768898, 79788986, 79796798, 79799588, 79869896, 79888868,
      79889984, 79897796])
  | 63 => (7, [
      19989999, 28899999, 29899998, 29989899, 29999979, 37998999, 38899899, 38989989, 38998998, 39699999,
      39888999, 39899898, 39989799, 39989988, 39997989, 39998997, 39999879, 47899989, 47979999, 47998899,
      48798999, 48899799, 48899988, 48979998, 48987999, 48989889, 48998898, 48999969, 49699899, 49789989,
      49798998, 49869999, 49888899, 49898979, 49899798, 49899987, 49978989, 49979997, 49987998, 49989699,
      49989888, 49995999, 49997889, 49998897, 49999779, 49999968, 54999999, 55999998, 56889999, 56998989,
      56999997, 57889998, 57897999, 57899889, 57979899, 57989979, 57998799, 57998988, 57999996, 58699989,
      58779999, 58798899, 58888989])
  | 64 => (8, [
      149989888, 158989888, 159899968, 159997888, 167989888, 168899968, 168997888, 169789888, 169979968,
      169998976, 176989888, 177899968, 177997888, 178789888, 178979968, 178998976, 179699968, 179797888,
      179869888, 179888896, 179898688, 179987968, 179989696, 179999488, 185989888, 186899968, 186997888,
      187789888, 187979968, 187998976, 188699968, 188797888, 188869888, 188888896, 188898688, 188987968,
      188989696, 188999488, 189589888, 189779968, 189798976, 189877888, 189889984, 189896896, 189899776,
      189949888, 189968896, 189978688, 189995968, 189997696, 189998848, 194989888, 195899968, 195997888,
      196789888, 196979968, 196998976, 197699968, 197797888, 197869888, 197888896, 197898688, 197987968,
      197989696])
  | 65 => (8, [
      169989995, 178998995, 179899895, 179989985, 188998985, 189879995, 189899885, 189989975, 189996995,
      196899995, 197999795, 198888995, 198998975, 199789895, 199879985, 199899875, 199988795, 199989965,
      199996985, 259999895, 269979995, 269999885, 276999995, 278988995, 279889895, 279979985, 279999875,
      286999985, 287997995, 288699995, 288898895, 288988985, 289799795, 289869995, 289889885, 289979975,
      289986995, 289998695, 289999865, 296889995, 296999975, 297989795, 297997985, 298699985, 298878995,
      298898885, 298988975, 298995995, 299697995, 299779895, 299799785, 299869985, 299889875, 299896895,
      299978795, 299979965, 299986985, 299998685, 299999855, 359989895, 368799995, 368998895, 369899795,
      369969995, 369989885])
  | 66 => (7, [
      67999998, 68989998, 68999898, 69979998, 69989898, 69999798, 69999996, 77899998, 77998998, 77999988,
      78889998, 78899898, 78988998, 78989988, 78998898, 78999888, 79879998, 79889898, 79899798, 79899996,
      79978998, 79979988, 79988898, 79989888, 79998798, 79998996, 79999788, 79999986, 87799998, 87898998,
      87899988, 87997998, 87998988, 87999978, 88789998, 88799898, 88888998, 88889988, 88898898, 88899888,
      88987998, 88988988, 88989978, 88997898, 88998888, 88999878, 89779998, 89789898, 89799798, 89799996,
      89878998, 89879988, 89888898, 89889888, 89898798, 89898996, 89899788, 89899986, 89977998, 89978988,
      89979978, 89987898, 89988888, 89989878, 89997798, 89997996])
  | 67 => (8, [
      158999998, 166999999, 168989899, 178898998, 178999699, 179899978, 186898999, 187899979, 188888899,
      188988997, 189889879, 189989977, 196988998, 197989978, 198797998, 198898699, 198958999, 198978898,
      198996988, 198998797, 199599988, 199798978, 199899679, 199959979, 199979878, 199997968, 199999777,
      258899899, 258999997, 266999998, 268969999, 268989898, 274999999, 276989899, 278798899, 278898997,
      278979799, 278997889, 278999698, 279799879, 279899977, 279998869, 286898998, 286999699, 287899978,
      288868999, 288888898, 288988996, 288989599, 289869979, 289889878, 289989976, 294898999, 295899979,
      296888899, 296988997, 297889879, 297989977, 298697899, 298797997, 298878799, 298896889, 298898698,
      298958998, 298978897, 298996987, 298998796])
  | 68 => (8, [
      188989988, 189989996, 189999788, 199699988, 199898888, 199999868, 286999988, 287999996, 288988988,
      289799888, 289988996, 289998788, 298979888, 299698988, 299799968, 299897888, 299979896, 299989688,
      299998868, 358999988, 359999996, 378889988, 379889996, 379899788, 386998988, 387998996, 388987988,
      389599988, 389798888, 389899868, 389987996, 389997788, 396989888, 397989896, 397999688, 398779988,
      398978888, 398999696, 399697988, 399779996, 399789788, 399798968, 399896888, 399899948, 399978896,
      399988688, 399997868, 458998988, 459998996, 468989888, 469989896, 469999688, 476899988, 477899996,
      478888988, 478989968, 479699888, 479888996, 479898788, 479959988, 479989976, 479999768, 486997988,
      487997996, 488879888, 488986988, 489598988, 489699968])
  | 69 => (8, [
      179899899, 186999999, 188998998, 189897999, 197899998, 197999979, 198798999, 198999789, 198999996,
      199889889, 199898997, 199969998, 199978899, 199998978, 199999599, 269998989, 278899989, 278988999,
      279899799, 279999987, 286999899, 287889999, 288989997, 288998898, 289799988, 289888998, 289897899,
      289899969, 289959999, 289988979, 296997999, 297899898, 297999879, 298789998, 298798899, 298889979,
      298978989, 298996998, 298999689, 298999896, 299599989, 299688999, 299889789, 299889996, 299895999,
      299898897, 299969898, 299978799, 299989977, 299998878, 299999499, 349999998, 359799999, 369989988,
      369998889, 378899889, 378979998, 378988899, 379789989, 379878999, 379899699, 379996989, 379999887,
      385999989, 386999799, 387889899, 387998988, 388779999, 388897989])
  | 70 => (9, [
      1799899990, 1889989990, 1898998990, 1899899890, 1899989980, 1969999990, 1979999980, 1988899990,
      1989989890, 1989999970, 1998899980, 1998979990, 1998998890, 1999798990, 1999899790, 1999987990,
      1999989880, 1999999960, 2599999990, 2699999890, 2788999990, 2798999980, 2799898990, 2799999790,
      2888999890, 2889799990, 2889988990, 2897989990, 2898997990, 2898999880, 2899799980, 2899879990,
      2899898890, 2899988980, 2899999690, 2969998990, 2977999990, 2979889990, 2979998980, 2987999980,
      2988898990, 2988999790, 2989799890, 2989889980, 2989969990, 2989988890, 2989998970, 2996899990,
      2997989890, 2997999970, 2998789990, 2998898980, 2998978990, 2998997890, 2998999780, 2999797990,
      2999799880, 2999879890, 2999889970, 2999898790, 2999969980, 2999986990, 2999988880, 2999998960,
      2999999590, 3599998990, 3689899990, 3699899980, 3699979990, 3699998890])
  | 71 => (8, [
      288999989, 378998999, 379899989, 388999988, 389989799, 398999699, 469898999, 478998998, 479899988,
      488999987, 489899699, 489969989, 489989798, 496998989, 497899979, 498979889, 498999698, 499995899,
      549999899, 569898998, 578998997, 579899987, 579968999, 586997999, 587898989, 588799979, 588978899,
      588999986, 589879889, 589899698, 589969988, 589989797, 596998988, 597899978, 597988799, 598499999,
      598889789, 598979888, 598999697, 599777999, 599969699, 599988869, 599995898, 649999898, 658989989,
      667999889, 669898997, 669999959, 677897999, 678798989, 678998996, 679699979, 679878899, 679899986,
      679968998, 686997998, 687898988, 688799978, 688888799, 688978898, 688999985, 689399999, 689789789,
      689879888, 689899697, 689969987, 689987879, 689989796, 695789999, 696998987, 697898699])
  | 72 => (8, [
      399999888, 489999888, 498999888, 499899888, 499989888, 499998888, 499999896, 499999968, 579999888,
      588999888, 589899888, 589989888, 589998888, 589999896, 589999968, 597999888, 598899888, 598989888,
      598998888, 598999896, 598999968, 599799888, 599889888, 599898888, 599899896, 599899968, 599979888,
      599988888, 599989896, 599989968, 599997888, 599998896, 599998968, 599999688, 599999976, 669999888,
      678999888, 679899888, 679989888, 679998888, 679999896, 679999968, 687999888, 688899888, 688989888,
      688998888, 688999896, 688999968, 689799888, 689889888, 689898888, 689899896, 689899968, 689979888,
      689988888, 689989896, 689989968, 689997888, 689998896, 689998968, 689999688, 689999976, 696999888,
      697899888, 697989888, 697998888, 697999896, 697999968, 698799888, 698889888, 698898888, 698899896])
  | 73 => (8, [
      499988899, 589997899, 598998799, 599898889, 599988898, 678889999, 689997898, 689999869, 697988989,
      698599999, 698998798, 699898888, 699959989, 699979699, 699988897, 768898999, 777899899, 778799989,
      778889998, 787997989, 789968989, 789988699, 789997897, 789999868, 796998889, 797898979, 797988988,
      798599998, 798969889, 798989599, 798998797, 799777999, 799869979, 799889689, 799898887, 799959988,
      799979698, 799988896, 829999999, 858999979, 868898998, 869879899, 875989999, 877899898, 878799988,
      878889997, 879977989, 879997699, 887997988, 887999959, 888978889, 888998599, 889589899, 889786999,
      889878979, 889898689, 889968988, 889988698, 889997896, 889999867, 895699999, 896998888, 897898978,
      897979789, 897988987, 897999499, 898599997, 898787899, 898879879, 898899589, 898969888, 898984999,
      898989598])
  | 74 => (9, [
      1398999998, 1399998998, 1498899998, 1498999898, 1499898998, 1499998898, 1598799998, 1598899898,
      1598999798, 1599798998, 1599898898, 1599998798, 1698699998, 1698799898, 1698899798, 1698999698,
      1699698998, 1699798898, 1699898798, 1699998698, 1798599998, 1798699898, 1798799798, 1798899698,
      1798999598, 1799598998, 1799698898, 1799798798, 1799898698, 1799998598, 1898499998, 1898599898,
      1898699798, 1898799698, 1898899598, 1898999498, 1899498998, 1899598898, 1899698798, 1899798698,
      1899898598, 1899998498, 1998399998, 1998499898, 1998599798, 1998699698, 1998799598, 1998899498,
      1998999398, 1999398998, 1999498898, 1999598798, 1999698698, 1999798598, 1999898498, 1999998398,
      2388999998, 2389998998, 2398989998, 2398999988, 2399988998, 2399998988, 2488899998, 2488999898,
      2489898998, 2489998898, 2498889998, 2498899988, 2498989898, 2498999888, 2499888998, 2499898988,
      2499988898, 2499998888])
  | 75 => (9, [
      1899999975, 1989999975, 1998999975, 1999899975, 1999989975, 1999998975, 1999999875, 2799999975,
      2889999975, 2898999975, 2899899975, 2899989975, 2899998975, 2899999875, 2979999975, 2988999975,
      2989899975, 2989989975, 2989998975, 2989999875, 2997999975, 2998899975, 2998989975, 2998998975,
      2998999875, 2999799975, 2999889975, 2999898975, 2999899875, 2999979975, 2999988975, 2999989875,
      2999997975, 2999998875, 2999999775, 3699999975, 3789999975, 3798999975, 3799899975, 3799989975,
      3799998975, 3799999875, 3879999975, 3888999975, 3889899975, 3889989975, 3889998975, 3889999875,
      3897999975, 3898899975, 3898989975, 3898998975, 3898999875, 3899799975, 3899889975, 3899898975,
      3899899875, 3899979975, 3899988975, 3899989875, 3899997975, 3899998875, 3899999775, 3969999975,
      3978999975, 3979899975, 3979989975, 3979998975, 3979999875, 3987999975, 3988899975, 3988989975,
      3988998975, 3988999875, 3989799975])
  | 76 => (9, [
      1699999888, 1797999988, 1798999996, 1889997988, 1898889988, 1899889996, 1899898888, 1968999988,
      1969999996, 1988989888, 1989989896, 1989998788, 1997898988, 1998898996, 1998989968, 1999779988,
      1999899688, 1999989976, 1999998868, 2698989988, 2699989996, 2699998888, 2797998988, 2798998996,
      2799879988, 2799999688, 2869989988, 2888799988, 2889799996, 2889979888, 2889996988, 2897999788,
      2898888988, 2898999796, 2899888996, 2899897888, 2899979968, 2968998988, 2969998996, 2978899888,
      2979899896, 2987979988, 2988899968, 2988979996, 2988988888, 2989689988, 2989899976, 2989988896,
      2989997788, 2995999888, 2996999896, 2997897988, 2998889788, 2998897996, 2998988968, 2999778988,
      2999889796, 2999898688, 2999949988, 2999988976, 2999997868, 3599979988, 3688899988, 3689899996,
      3698988988, 3699988996, 3699997888, 3778999888, 3779999896, 3788999968, 3789789988, 3789999976,
      3797997988, 3798989788, 3798997996, 3799878988])
  | 77 => (9, [
      1779998999, 1789998989, 1799998979, 1879998899, 1888799999, 1889799998, 1889998889, 1898799989,
      1899799988, 1899887999, 1899998879, 1978889999, 1979889998, 1979998799, 1987898999, 1988799899,
      1988889989, 1988898998, 1989799898, 1989889988, 1989898997, 1989977999, 1989998789, 1997898989,
      1998799889, 1998889979, 1998898988, 1998986999, 1999679999, 1999799888, 1999887899, 1999889978,
      1999898987, 1999977989, 1999986998, 1999998779, 2689898999, 2699898989, 2779988999, 2788997999,
      2789898899, 2789988989, 2789997998, 2798699999, 2798997989, 2799699998, 2799898889, 2799988979,
      2799997988, 2867999999, 2868999998, 2869999997, 2877999989, 2878999988, 2879988899, 2879999987,
      2887999979, 2888789999, 2888997899, 2888999978, 2889789998, 2889898799, 2889988889, 2889997898,
      2889999977, 2897798999, 2897999969, 2898699899, 2898789989, 2898798998, 2898997889, 2898999968,
      2899699898, 2899789988, 2899798997, 2899877999, 2899898789])
  | 78 => (9, [
      1699999998, 1799999898, 1898899998, 1899999798, 1988989998, 1997998998, 1998899898, 1998989988,
      1999987998, 1999998996, 1999999698, 2699899998, 2789989998, 2798998998, 2799899898, 2799989988,
      2889989898, 2898799998, 2898998898, 2899899798, 2899969998, 2899989888, 2968999998, 2978999988,
      2979997998, 2988889998, 2988999978, 2989989798, 2989997988, 2997898998, 2998799898, 2998889988,
      2998998798, 2998999968, 2999887998, 2999898996, 2999899698, 2999969898, 2999989788, 2999997978,
      3599998998, 3699799998, 3699998898, 3769999998, 3779999988, 3789889998, 3789999978, 3798898998,
      3799799898, 3799889988, 3799998798, 3799999968, 3869999898, 3879979998, 3879999888, 3886999998,
      3888988998, 3888999996, 3889889898, 3889979988, 3889999878, 3896999988, 3897997998, 3898699998,
      3898898898, 3898988988, 3898999986, 3899799798, 3899869998, 3899889888, 3899979978, 3899986998,
      3899997996, 3899998698, 3899999868, 3968899998, 3969999798, 3978899988])
  | 79 => (9, [
      1789999999, 1999899997, 2789999998, 2898989899, 2899899979, 2987999989, 2989997899, 2997889999,
      2999899996, 3789999997, 3799798999, 3879999799, 3898989898, 3899899978, 3899978899, 3978899899,
      3987999988, 3988988989, 3989699989, 3989997898, 3997889998, 3998878999, 3998999869, 3999589999,
      3999899995, 4689999979, 4699889989, 4787989999, 4789999996, 4799798998, 4799998789, 4878997999,
      4879999798, 4898898889, 4898969989, 4898989897, 4899899977, 4899978898, 4969998889, 4978899898,
      4979888899, 4979959999, 4986998899, 4987999987, 4988988988, 4988989699, 4989699988, 4989899779,
      4989977989, 4989997897, 4997798989, 4997889997, 4998878998, 4998999868, 4999589998, 4999789789,
      4999796899, 4999867999, 4999899994, 4999988869, 4999995979, 5589898999, 5598999799, 5689999978,
      5697899899, 5699889988, 5768999899, 5779799989, 5787989998, 5788978999, 5789689999, 5789999995,
      5796799999, 5798989879, 5798996989, 5799798997, 5799899959, 5799998788, 5799999499])
  | 80 => (10, [
      29999998880, 38999998880, 39899998880, 39989998880, 39998998880, 39999898880, 39999988880,
      39999998960, 39999999680, 47999998880, 48899998880, 48989998880, 48998998880, 48999898880,
      48999988880, 48999998960, 48999999680, 49799998880, 49889998880, 49898998880, 49899898880,
      49899988880, 49899998960, 49899999680, 49979998880, 49988998880, 49989898880, 49989988880,
      49989998960, 49989999680, 49997998880, 49998898880, 49998988880, 49998998960, 49998999680,
      49999798880, 49999888880, 49999898960, 49999899680, 49999978880, 49999988960, 49999989680,
      49999996880, 49999999760, 56999998880, 57899998880, 57989998880, 57998998880, 57999898880,
      57999988880, 57999998960, 57999999680, 58799998880, 58889998880, 58898998880, 58899898880,
      58899988880, 58899998960, 58899999680, 58979998880, 58988998880, 58989898880, 58989988880,
      58989998960, 58989999680, 58997998880, 58998898880, 58998988880, 58998998960, 58998999680,
      58999798880, 58999888880, 58999898960, 58999899680, 58999978880, 58999988960, 58999989680,
      58999996880, 58999999760, 59699998880])
  | 81 => (9, [
      1899999999, 2799999999, 2989999998, 2998999989, 2999899899, 2999988999, 3699999999, 3889999998,
      3898999989, 3899899899, 3899988999, 3979999989, 3988999899, 3989898999, 3989979999, 3997998999,
      3998889999, 3998999997, 3999699999, 3999899988, 3999989898, 3999989979, 3999997998, 3999998889,
      3999999699, 4599999999, 4789999998, 4798999989, 4799899899, 4799988999, 4879999989, 4888999899,
      4889898999, 4889979999, 4897998999, 4898889999, 4898999997, 4899699999, 4899899988, 4899989898,
      4899989979, 4899997998, 4899998889, 4899999699, 4969999899, 4978998999, 4979889999, 4979999997,
      4987989999, 4988799999, 4988999988, 4989899898, 4989899979, 4989988998, 4989989889, 4989997989,
      4989998799, 4996899999, 4997999898, 4997999979, 4998898998, 4998899889, 4998979998, 4998988989,
      4998989799, 4998997899, 4999789998, 4999798989, 4999799799, 4999879989, 4999888899, 4999896999,
      4999899996, 4999969899, 4999977999, 4999989987, 4999998897, 4999998978, 4999999788, 4999999869,
      5499999999])
  | 82 => (9, [
      4889999998, 4899999898, 4989998998, 4999998898, 5888999998, 5889999988, 5898999898, 5899999888,
      5988998998, 5989998988, 5998998898, 5999699998, 5999899996, 5999998888, 6887999998, 6888999988,
      6889999978, 6897999898, 6898999888, 6899999878, 6987998998, 6988998988, 6989998978, 6997998898,
      6998699998, 6998899996, 6998998888, 6999699988, 6999899986, 6999998878, 7779989998, 7789989898,
      7799989798, 7879988998, 7886999998, 7887999988, 7888999978, 7889988898, 7889999968, 7896999898,
      7897999888, 7898999878, 7899988798, 7899999868, 7979987998, 7986998998, 7987998988, 7988998978,
      7989987898, 7989998968, 7996998898, 7997699998, 7997899996, 7997998888, 7998699988, 7998899986,
      7998998878, 7999699978, 7999899976, 7999987798, 7999998868, 8778989998, 8779989988, 8788989898,
      8789989888, 8798989798, 8799989788, 8878988998, 8879988988, 8885999998, 8886999988, 8887999978,
      8888988898, 8888999968, 8889689998, 8889889996, 8889988888, 8889999958, 8895999898, 8896999888,
      8897999878, 8898988798])
  | 83 => (9, [
      6969998999, 6999878999, 7698899999, 7798997999, 7799998979, 7898998889, 7899969989, 7899999869,
      7969998998, 7979898989, 7987988999, 7988989979, 7997699999, 7997998799, 7998969899, 7998999779,
      7999878998, 8589899999, 8689997999, 8698899998, 8789998889, 8798997998, 8799998978, 8878988999,
      8879989979, 8888699999, 8888998799, 8889969899, 8889999779, 8898998888, 8899969988, 8899979699,
      8899999868, 8969898899, 8969998997, 8978989889, 8979898988, 8987988998, 8988797999, 8988989978,
      8988999689, 8989798979, 8997699998, 8997888989, 8997998798, 8998889969, 8998969898, 8998999778,
      8999778899, 8999878997, 9399999899, 9589899998, 9599799989, 9689997998, 9698799899, 9698899997,
      9699897989, 9769988999, 9779699999, 9779998799, 9789998888, 9798897899, 9798997997, 9799868999,
      9799898879, 9799995989, 9799998977, 9869989889, 9878988998, 9879797999, 9879989978, 9879999689,
      9888699998, 9888888989, 9888998798, 9889889969, 9889969898, 9889999778, 9896978999, 9897979979,
      9898599989, 9898898789, 9898995899])
  | 84 => (10, [
      15998999988, 16899899988, 16989989988, 16998998988, 16998999996, 16999899888, 17699999988,
      17799999888, 17888999988, 17899898988, 17899899996, 17899999788, 17988999888, 17989799988,
      17989988988, 17989989996, 17997989988, 17998997988, 17998998996, 17999879988, 17999898888,
      17999899896, 17999999688, 18699998988, 18699999996, 18789899988, 18799979988, 18799998888,
      18799999896, 18879989988, 18888998988, 18888999996, 18889899888, 18896999988, 18898889988,
      18899897988, 18899898996, 18899979888, 18899989968, 18899998788, 18899999796, 18959999988,
      18978899988, 18979989888, 18979999968, 18988979988, 18988998888, 18988999896, 18989798988,
      18989799996, 18989899788, 18989987988, 18989988996, 18996999888, 18997799988, 18997988988,
      18997989996, 18998889888, 18998899968, 18998996988, 18998997996, 18999689988, 18999878988,
      18999879996, 18999897888, 18999898896, 18999979788, 18999989868, 18999998688, 18999999696,
      18999999948, 19589999988, 19689999888, 19698989988, 19699997988, 19699998996, 19778999988,
      19789898988, 19789899996, 19789999788, 19797899988, 19798989888, 19798999968, 19799789988])
  | 85 => (10, [
      19997999995, 19999988995, 28799999995, 28989999985, 28998899995, 29898998995, 29997989995,
      29998999795, 29999799985, 29999978995, 29999998885, 36989999995, 37999799995, 37999998895,
      38799989995, 38889999895, 38899898995, 38899999975, 38978999995, 38989989985, 38998889995,
      38999899795, 39789899995, 39799997995, 39896999995, 39898988995, 39899799895, 39899998795,
      39979899985, 39988799995, 39988998895, 39989997985, 39997979995, 39997999885, 39998897995,
      39998989795, 39998998975, 39999789985, 39999968995, 39999988885, 39999999595, 46899999985,
      46989989995, 47979899995, 47989997995, 47997999895, 47998998985, 47999789995, 47999988895,
      48698999995, 48799979995, 48799999885, 48879998995, 48888999985, 48889989895, 48897899995,
      48899888995, 48899989975, 48978989995, 48979999795, 48989699995, 48989898895, 48989979985,
      48989999875, 48998879995, 48998899885, 48999797995, 48999889795, 48999898975, 48999996895,
      48999999955, 49699899985, 49769999995, 49789889995, 49797998995, 49799987995, 49879899895,
      49889798995, 49889899975, 49889997895, 49896989995, 49897999795, 49898799985, 49898978995,
      49898998885])
  | 86 => (10, [
      17999899988, 17999988998, 18889999988, 18898989998, 18987999998, 18999996998, 19898997998,
      19998998798, 19999799888, 19999888898, 25989999998, 27799998998, 27899999798, 27989899898,
      27999899978, 27999988988, 28698999998, 28879999898, 28889999978, 28898989988, 28899989996,
      28969899998, 28987999988, 28988999996, 28996989998, 28999698998, 28999969898, 28999996988,
      29799898898, 29859999998, 29889798998, 29898699998, 29898997988, 29899899698, 29899997996,
      29979969998, 29989799798, 29996997998, 29998998788, 29999799878, 29999888888, 29999977898,
      29999998796, 35989999988, 35998989998, 36998997998, 37799998988, 37897998998, 37899999788,
      37989899888, 37989988898, 37997999798, 37998889898, 37999779998, 37999899968, 37999988978,
      38698999988, 38699999996, 38796999998, 38799979898, 38879999888, 38888989898, 38889879998,
      38889999968, 38898989978, 38899989986, 38969899988, 38969988998, 38977999898, 38978889998,
      38987999978, 38988999986, 38989996898, 38989999994, 38996989988, 38997989996, 38998897898,
      38999698988, 38999787998, 38999969888, 38999996978, 39779979998, 39799898888, 39799987898,
      39859999988, 39868989998])
  | 87 => (10, [
      16998999999, 17999999988, 18799899999, 18979989999, 18997998999, 18999799899, 18999979989,
      18999997998, 19699999998, 19799999799, 19869999999, 19889989989, 19899899898, 19899988899,
      19988989899, 19989798999, 19989999969, 19996999989, 19997889999, 19998998988, 19999799997,
      19999888998, 19999899699, 19999977999, 19999998879, 25989999999, 26899999989, 26998999899,
      27899997999, 27988998999, 27998999997, 27999699999, 27999999888, 28599999999, 28799899899,
      28898998989, 28899799998, 28899888999, 28979989899, 28987999989, 28988889999, 28989998988,
      28997998899, 28998979998, 28999799799, 28999898979, 28999979889, 28999997898, 28999999986,
      29699999898, 29789898999, 29797989999, 29799899997, 29799988998, 29799999699, 29869999899,
      29878899999, 29888989998, 29889989889, 29897999979, 29898889989, 29898996999, 29899779999,
      29899899798, 29899988799, 29899998978, 29969899998, 29969988999, 29979799989, 29979989997,
      29987997999, 29988989799, 29988999978, 29989798899, 29989889988, 29989978989, 29989996998,
      29989999869, 29995999998, 29996999889, 29997889899, 29997998997, 29998698999, 29998899969,
      29998959999, 29998998888, 29999789979])
  | 88 => (10, [
      29999999968, 38999999968, 39989999968, 39999899968, 39999998968, 47999999968, 48989999968,
      48999899968, 48999998968, 49979999968, 49989899968, 49989998968, 49999799968, 49999898968,
      49999997968, 56999999968, 57989999968, 57999899968, 57999998968, 58979999968, 58989899968,
      58989998968, 58999799968, 58999898968, 58999997968, 59969999968, 59979899968, 59979998968,
      59989799968, 59989898968, 59989997968, 59999699968, 59999798968, 59999897968, 59999996968,
      65999999968, 66989999968, 66999899968, 66999998968, 67979999968, 67989899968, 67989998968,
      67999799968, 67999898968, 67999997968, 68969999968, 68979899968, 68979998968, 68989799968,
      68989898968, 68989997968, 68999699968, 68999798968, 68999897968, 68999996968, 69959999968,
      69969899968, 69969998968, 69979799968, 69979898968, 69979997968, 69989699968, 69989798968,
      69989897968, 69989996968, 69999599968, 69999698968, 69999797968, 69999896968, 69999995968,
      69999999928, 74999999968, 75989999968, 75999899968, 75999998968, 76979999968, 76989899968,
      76989998968, 76999799968, 76999898968, 76999997968, 77969999968, 77979899968, 77979998968,
      77989799968, 77989898968, 77989997968, 77999699968])
  | 89 => (10, [
      18899999999, 19989999998, 28899999998, 29898999989, 29989999997, 37999989989, 37999997999,
      38899999997, 39898999988, 39899889899, 39899969999, 39979989899, 39987999899, 39989999996,
      39999998879, 47999989988, 47999997998, 47999998799, 48889989899, 48897999899, 48899999996,
      48998989979, 48998997989, 48999798989, 49698999899, 49799989979, 49799997989, 49898999987,
      49899889898, 49899969998, 49979989898, 49987999898, 49989999995, 49999998878, 49999999679,
      56998989899, 57799989899, 57989898989, 57999989987, 57999997997, 57999998798, 57999999599,
      58889989898, 58897999898, 58899999995, 58998989978, 58998997988, 58998998789, 58999798988,
      58999799789, 58999879889, 58999887899, 58999959989, 58999967999, 59698999898, 59799989978,
      59799997988, 59799998789, 59888989889, 59888997899, 59889798899, 59889878999, 59896999889,
      59897888999, 59898689999, 59898999986, 59899889897, 59899969997, 59969898899, 59969978999,
      59977988999, 59978789999, 59979989897, 59985998999, 59986799999, 59987999897, 59989899869,
      59989979969, 59989987979, 59989995989, 59989999994, 59997989969, 59997997979, 59998798979,
      59999599979, 59999998877, 59999999678, 66899898989, 66979998989])
  | 90 => (11, [
      189999999990, 198999999990, 199899999990, 199989999990, 199998999990, 199999899990, 199999989990,
      199999998990, 199999999890, 199999999980, 279999999990, 288999999990, 289899999990, 289989999990,
      289998999990, 289999899990, 289999989990, 289999998990, 289999999890, 289999999980, 297999999990,
      298899999990, 298989999990, 298998999990, 298999899990, 298999989990, 298999998990, 298999999890,
      298999999980, 299799999990, 299889999990, 299898999990, 299899899990, 299899989990, 299899998990,
      299899999890, 299899999980, 299979999990, 299988999990, 299989899990, 299989989990, 299989998990,
      299989999890, 299989999980, 299997999990, 299998899990, 299998989990, 299998998990, 299998999890,
      299998999980, 299999799990, 299999889990, 299999898990, 299999899890, 299999899980, 299999979990,
      299999988990, 299999989890, 299999989980, 299999997990, 299999998890, 299999998980, 299999999790,
      299999999880, 299999999970, 369999999990, 378999999990, 379899999990, 379989999990, 379998999990,
      379999899990, 379999989990, 379999998990, 379999999890, 379999999980, 387999999990, 388899999990,
      388989999990, 388998999990, 388999899990, 388999989990, 388999998990, 388999999890, 388999999980,
      389799999990, 389889999990, 389898999990, 389899899990, 389899989990, 389899998990])
  | 91 => (10, [
      29999899999, 39998899999, 39999899998, 49997899999, 49998899998, 49999899997, 59996899999,
      59997899998, 59998899997, 59999899996, 64999999999, 65999998999, 66999997999, 67999996999,
      68999995999, 69995899999, 69996899998, 69997899997, 69998899996, 69999899995, 69999994999,
      74998999999, 74999999998, 75899899999, 75989989999, 75998998999, 75999899899, 75999989989,
      75999998998, 76899898999, 76989988999, 76998997999, 76999898899, 76999988989, 76999997998,
      77799979999, 77899897999, 77899979899, 77989987999, 77998996999, 77999897899, 77999979799,
      77999987989, 77999996998, 78799978999, 78899896999, 78899978899, 78989986999, 78998995999,
      78999896899, 78999978799, 78999986989, 78999995998, 79799977999, 79899895999, 79899977899,
      79989985999, 79994899999, 79995899998, 79996899997, 79997899996, 79998899995, 79998994999,
      79999895899, 79999899994, 79999977799, 79999985989, 79999994998, 84997999999, 84998999998,
      84999999997, 85898899999, 85899899998, 85988989999, 85989989998, 85997998999, 85998899899,
      85998989989, 85998998998, 85999899898, 85999989988, 85999998997, 86799799999, 86889889999,
      86898898999, 86899799899, 86899889989, 86899898998, 86979979999, 86988988999, 86989889899])
  | 92 => (11, [
      158998999988, 159999989888, 159999998996, 167899999988, 168989999888, 168999997988, 169799999996,
      169898998988, 169969999988, 169998979988, 169999899896, 178799998988, 178899979988, 178988989988,
      178999898888, 178999989968, 179698999988, 179889998888, 179898899888, 179899789988, 179899996988,
      179979898988, 179988799988, 179989979888, 179989988996, 179997999896, 179998889996, 179999799968,
      179999977988, 179999998688, 186998999888, 186999889988, 187889989988, 187978999988, 187989999968,
      187999699988, 187999989788, 187999998896, 188599999988, 188799899888, 188889799988, 188898999896,
      188899889996, 188979989888, 188979998996, 188988899996, 188989987988, 188997998888, 188998888988,
      188999799788, 188999899976, 189689999888, 189699997988, 189779899988, 189789989996, 189799978988,
      189799999688, 189878999996, 189888988988, 189889899788, 189889999976, 189896999888, 189897889988,
      189899699996, 189899897888, 189899959988, 189899988968, 189899989796, 189959989988, 189977998988,
      189979799888, 189986899988, 189988969988, 189988998968, 189988999796, 189989797988, 189989889896,
      189996989996, 189997899968, 189998698988, 189998988788, 189998997896, 189999878888, 189999887996,
      189999899588, 189999969968, 189999998948, 189999999776, 195899999888, 195989899988, 195999989996,
      196879999988])
  | 93 => (10, [
      49999999998, 59899899999, 59999999898, 67899999999, 68989999989, 69799989999, 69899899899,
      69989899998, 69989988999, 69999979989, 69999999798, 77899999899, 77989999998, 78989999889,
      78996999999, 78998899989, 78999789999, 78999979998, 79799989899, 79889799999, 79889989998,
      79899899799, 79989899898, 79989988899, 79997998989, 79998799998, 79998888999, 79998989997,
      79999898979, 79999979889, 79999999698, 79999999977, 86998999989, 86999889999, 87889899999,
      87899999799, 87989999898, 87998899998, 87998988999, 87999998979, 88698999999, 88799997999,
      88888998999, 88898989989, 88899879999, 88899999969, 88977999999, 88979899989, 88989996999,
      88989999789, 88996999899, 88997998998, 88998899889, 88999789899, 88999898988, 88999979898,
      88999987989, 88999999986, 89699998989, 89788999989, 89789889999, 89799989799, 89889799899,
      89889989898, 89889997989, 89897999988, 89898699999, 89898889998, 89898978999, 89899899699,
      89899899978, 89899988979, 89978998989, 89979799998, 89979888999, 89979989997, 89987979999,
      89988989979, 89989879989, 89989899798, 89989988799, 89989999959, 89997998889, 89998799898,
      89998888899, 89998989897, 89998997988, 89999697999, 89999798997, 89999887998, 89999898879,
      89999899995, 89999976999])
  | 94 => (11, [
      179798999998, 179889999988, 179989899898, 179999979988, 186989999998, 187899999898, 188898998998,
      188899899988, 188989998988, 188999799898, 189799988998, 189799999996, 189899998888, 189998798998,
      189999699988, 189999898798, 195999899998, 196999998898, 197987999998, 197998997998, 197999898988,
      198888989998, 198897999898, 198899987998, 198899998996, 198979989988, 198988999888, 198998969998,
      198999997888, 199679999998, 199789979998, 199798989898, 199889989888, 199896998998, 199897899988,
      199898999788, 199899959998, 199987998988, 199988789998, 199988899978, 199989889798, 199989999778,
      199997799898, 199998899698, 199998996988, 199999787998, 199999798996, 199999897978, 199999969888,
      199999999498, 269899898998, 269978999998, 269989997998, 278988899998, 278989999798, 278999897998,
      279798999988, 279889889998, 279889999978, 279898899898, 279899999698, 279979988998, 279979999996,
      279988998898, 279989899888, 279999869998, 279999979978, 279999996898, 286898999998, 286989999988,
      287799989998, 287899999888, 287998799998, 287999899798, 288898998988, 288899789998, 288899899978,
      288989888998, 288989899996, 288989998978, 288998898898, 288999799888, 288999998698, 289799988988,
      289799999986, 289859999998, 289899888898, 289899899896, 289899998878, 289969979998, 289978989898,
      289986899998, 289987999798, 289989987898])
  | 95 => (11, [
      199989999995, 289999998995, 298999899995, 299989989995, 299998999985, 369999999995, 389989899995,
      389999988995, 397999999985, 398898999995, 398999889995, 399799998995, 399899999795, 399989979995,
      399997999895, 399998989985, 399999897995, 399999998885, 469999989995, 479799999995, 479999898995,
      479999999885, 488989999985, 488999799995, 489888999995, 489989889995, 489998899985, 489999978995,
      496899999995, 497998999895, 497999989985, 498898989995, 498899998895, 498997998995, 498999879995,
      498999997985, 498999999695, 499789899995, 499799988995, 499879999895, 499889999975, 499898997995,
      499899799985, 499899989795, 499977999995, 499979998985, 499989798995, 499989899885, 499989969995,
      499997989895, 499998979985, 499998998795, 499999699895, 499999887995, 499999899965, 499999988885,
      559999899995, 569999979995, 578899999895, 578997999995, 578999998985, 579799989995, 579898998995,
      579979999985, 579989799995, 579998999795, 579999888995, 579999989885, 587889999995, 587999899985,
      588898899995, 588988999895, 588989989985, 588998999975, 588999789995, 589599999995, 589799898995,
      589799999885, 589888989995, 589889998895, 589897999985, 589899899795, 589899998975, 589987998995,
      589989879995, 589989997985, 589989999695, 589997899895, 589998889985, 589999797995, 589999898885,
      589999968995, 589999999775, 595999999895, 596899989995])
  | 96 => (11, [
      199999989888, 199999999968, 289999989888, 289999999968, 298999989888, 298999999968, 299899989888,
      299899999968, 299989989888, 299989999968, 299998989888, 299998999968, 299999889888, 299999899968,
      299999997888, 379999989888, 379999999968, 388999989888, 388999999968, 389899989888, 389899999968,
      389989989888, 389989999968, 389998989888, 389998999968, 389999889888, 389999899968, 389999997888,
      397999989888, 397999999968, 398899989888, 398899999968, 398989989888, 398989999968, 398998989888,
      398998999968, 398999889888, 398999899968, 398999997888, 399799989888, 399799999968, 399889989888,
      399889999968, 399898989888, 399898999968, 399899889888, 399899899968, 399899997888, 399979989888,
      399979999968, 399988989888, 399988999968, 399989889888, 399989899968, 399989997888, 399997989888,
      399997999968, 399998889888, 399998899968, 399998997888, 399999789888, 399999799968, 399999897888,
      399999969888, 399999979968, 399999988896, 399999998688, 399999998976, 469999989888, 469999999968,
      478999989888, 478999999968, 479899989888, 479899999968, 479989989888, 479989999968, 479998989888,
      479998999968, 479999889888, 479999899968, 479999997888, 487999989888, 487999999968, 488899989888,
      488899999968, 488989989888, 488989999968, 488998989888, 488998999968, 488999889888, 488999899968,
      488999997888, 489799989888, 489799999968, 489889989888, 489889999968])
  | 97 => (11, [
      196999999999, 199999889899, 199999999897, 288998899999, 288999999979, 296999999998, 298889989999,
      298999987999, 299899989889, 299989969999, 299998699999, 299999799979, 299999889898, 299999999896,
      369997999999, 378989899999, 379999899889, 387899999899, 388898999989, 388998899998, 388999979899,
      388999999978, 389989699999, 389998979989, 396999889999, 396999999997, 397988998999, 397999998799,
      398889989998, 398899799899, 398998998889, 398999987998, 399679999999, 399789997999, 399798989899,
      399898799989, 399899899969, 399899989888, 399899995999, 399979988989, 399989969998, 399996898999,
      399997998979, 399998699998, 399999779899, 399999799978, 399999889897, 399999999895, 459988999999,
      459999999799, 469997999998, 477998989999, 478889999989, 478989899998, 478999997989, 479799988999,
      479898899899, 479899999879, 479989979989, 479999899888, 487899999898, 487979998999, 488797999999,
      488898999988, 488989998889, 488998789999, 488998899997, 488999889979, 488999979898, 488999999977,
      489789989899, 489889799989, 489897979999, 489899987899, 489987898999, 489988998979, 489989699998,
      489998898799, 489998979988, 489999797989, 489999998779, 496899989989, 496999889998, 496999999996,
      497789899999, 497899897999, 497969999899, 497988998998, 497999969989, 497999998798, 498799899889,
      498889879999, 498889989997, 498897998899, 498899799898, 498968999989, 498979798999])
  | 98 => (11, [
      299999998988, 389999899988, 398899989998, 398999999978, 399979998998, 399989999996, 399999799898,
      478998999998, 488999997998, 489979899998, 489989998898, 489999999896, 497998999898, 498799899998,
      498979999988, 499799999798, 499897989998, 499898999888, 499989889988, 499997999978, 499998978998,
      499999988888, 569989999988, 578999898998, 579899979998, 579989899898, 579996999998, 579999989978,
      579999998798, 587999998988, 588988989998, 588989999888, 589698999998, 589799988998, 589899998978,
      589997997998, 589998879998, 589999889888, 597989799998, 597999898898, 598888998998, 598898999996,
      598899979898, 598959999998, 598989899798, 598989987998, 598996999898, 598998979988, 598999689998,
      598999988996, 598999989878, 598999998698, 599699997998, 599797899998, 599878999898, 599889799988,
      599898888998, 599899898888, 599969889998, 599977999988, 599979988898, 599989989896, 599989999598,
      599998898978, 599998995998, 599999789798, 599999877998, 659998989998, 659999999888, 668999799998,
      669898998998, 669969999998, 669999899798, 669999987998, 677999899988, 678789999998, 678998989898,
      678999999788, 679799889998, 679899899978, 679899996998, 679979989988, 679997898998, 686899989998,
      686999999978, 687979998998, 687989999996, 687999799898, 688799989988, 688888899998, 688898998898,
      688899999968, 688969999898, 688989888998, 688997998988, 688999889996, 688999899698, 688999987898])
  | 99 => (11, [
      198999999999, 199989999999, 199999899999, 199999998999, 199999999989, 288999999999, 289989999999,
      289999899999, 289999998999, 289999999989, 298899999999, 298998999999, 298999989999, 298999999899,
      298999999998, 299889999999, 299899899999, 299899998999, 299899999989, 299988999999, 299989989999,
      299989999899, 299989999998, 299998899999, 299998998999, 299998999989, 299999889999, 299999899899,
      299999899998, 299999988999, 299999989989, 299999998899, 299999998998, 299999999889, 299999999988,
      378999999999, 379989999999, 379999899999, 379999998999, 379999999989, 388899999999, 388998999999,
      388999989999, 388999999899, 388999999998, 389889999999, 389899899999, 389899998999, 389899999989,
      389988999999, 389989989999, 389989999899, 389989999998, 389998899999, 389998998999, 389998999989,
      389999889999, 389999899899, 389999899998, 389999988999, 389999989989, 389999998899, 389999998998,
      389999999889, 389999999988, 398799999999, 398898999999, 398899989999, 398899999899, 398899999998,
      398997999999, 398998989999, 398998999899, 398998999998, 398999979999, 398999989899, 398999989998,
      398999999799, 398999999898, 398999999997, 399789999999, 399799899999, 399799998999, 399799999989,
      399888999999, 399889989999, 399889999899, 399889999998, 399898899999, 399898998999, 399898999989,
      399899889999, 399899899899, 399899899998, 399899988999, 399899989989, 399899998899, 399899998998,
      399899999889])
  | 100 => (13, [
      19999999999900, 28999999999900, 29899999999900, 29989999999900, 29998999999900, 29999899999900,
      29999989999900, 29999998999900, 29999999899900, 29999999989900, 29999999998900, 29999999999800,
      37999999999900, 38899999999900, 38989999999900, 38998999999900, 38999899999900, 38999989999900,
      38999998999900, 38999999899900, 38999999989900, 38999999998900, 38999999999800, 39799999999900,
      39889999999900, 39898999999900, 39899899999900, 39899989999900, 39899998999900, 39899999899900,
      39899999989900, 39899999998900, 39899999999800, 39979999999900, 39988999999900, 39989899999900,
      39989989999900, 39989998999900, 39989999899900, 39989999989900, 39989999998900, 39989999999800,
      39997999999900, 39998899999900, 39998989999900, 39998998999900, 39998999899900, 39998999989900,
      39998999998900, 39998999999800, 39999799999900, 39999889999900, 39999898999900, 39999899899900,
      39999899989900, 39999899998900, 39999899999800, 39999979999900, 39999988999900, 39999989899900,
      39999989989900, 39999989998900, 39999989999800, 39999997999900, 39999998899900, 39999998989900,
      39999998998900, 39999998999800, 39999999799900, 39999999889900, 39999999898900, 39999999899800,
      39999999979900, 39999999988900, 39999999989800, 39999999997900, 39999999998800, 39999999999700,
      46999999999900, 47899999999900, 47989999999900, 47998999999900, 47999899999900, 47999989999900,
      47999998999900, 47999999899900, 47999999989900, 47999999998900, 47999999999800, 48799999999900,
      48889999999900, 48898999999900, 48899899999900, 48899989999900, 48899998999900, 48899999899900,
      48899999989900, 48899999998900, 48899999999800, 48979999999900])
  | 101 => (12, [
      2918999999999, 2919999899999, 2919999999989, 2928998999999, 2928999999899, 2929998899999,
      2929998999989, 2929999899899, 2929999999889, 2938997999999, 2938998999899, 2938999999799,
      2939997899999, 2939997999989, 2939998899899, 2939998999889, 2939999899799, 2939999999789,
      2948996999999, 2948997999899, 2948998999799, 2948999999699, 2949996899999, 2949996999989,
      2949997899899, 2949997999889, 2949998899799, 2949998999789, 2949999899699, 2949999999689,
      2958995999999, 2958996999899, 2958997999799, 2958998999699, 2958999999599, 2959995899999,
      2959995999989, 2959996899899, 2959996999889, 2959997899799, 2959997999789, 2959998899699,
      2959998999689, 2959999899599, 2959999999589, 2968994999999, 2968995999899, 2968996999799,
      2968997999699, 2968998999599, 2968999999499, 2969994899999, 2969994999989, 2969995899899,
      2969995999889, 2969996899799, 2969996999789, 2969997899699, 2969997999689, 2969998899599,
      2969998999589, 2969999899499, 2969999999489, 2978993999999, 2978994999899, 2978995999799,
      2978996999699, 2978997999599, 2978998999499, 2978999999399, 2979993899999, 2979993999989,
      2979994899899, 2979994999889, 2979995899799, 2979995999789, 2979996899699, 2979996999689,
      2979997899599, 2979997999589, 2979998899499, 2979998999489, 2979999899399, 2979999999389,
      2988992999999, 2988993999899, 2988994999799, 2988995999699, 2988996999599, 2988997999499,
      2988998999399, 2988999999299, 2989992899999, 2989992999989, 2989993899899, 2989993999889,
      2989994899799, 2989994999789, 2989995899699, 2989995999689, 2989996899599])
  | 102 => (11, [
      599999998998, 699899989998, 699989999898, 699999898998, 699999999978, 779989999998, 789998999898,
      789999998988, 798989998998, 798998999988, 798999989898, 798999999996, 799879999998, 799899889998,
      799989899898, 799999798998, 799999899978, 799999997898, 869998999998, 878999989998, 879989899998,
      879999997998, 887899999998, 888998998998, 889799999898, 889888999998, 889899989988, 889989979998,
      889989999888, 889998899898, 889999898988, 889999999968, 897997999998, 897999988998, 898799999988,
      898889989998, 898979999898, 898989898998, 898989999978, 898998899988, 898999889898, 898999899996,
      898999996998, 899879899998, 899889997998, 899897999898, 899898998988, 899899789998, 899899988898,
      899899998996, 899986999998, 899988988998, 899989799898, 899989998798, 899997989988, 899998979898,
      899998989996, 899998999788, 899999698998, 899999799978, 899999897898, 899999978988, 899999989698,
      899999998878, 899999999796, 969799999998, 969989999988, 969998899998, 978979999998, 978999889998,
      979897999998, 979899988998, 979989799998, 979989998898, 979998979998, 979998999888, 979999897998,
      979999989798, 979999998978, 979999999896, 986999999898, 987899899998, 988799998998, 988898989998,
      988899999798, 988988999898, 988989998988, 988998898998, 988998999978, 988999969998, 988999989888,
      988999999986, 989689999998, 989799899898, 989879999988, 989888899998, 989898997998, 989899889988,
      989969989998, 989989879998, 989989899888, 989995999998])
  | 103 => (12, [
      1599998998999, 1699899999889, 1699979999989, 1699987999999, 1699999899898, 1779999999898,
      1788899999899, 1788979999999, 1789898999989, 1789998899998, 1789999699999, 1798898899999,
      1798989999997, 1799889989998, 1799989978999, 1799999897899, 1799999999869, 1869998999998,
      1869999799999, 1878898999999, 1879999997899, 1888999999879, 1889989998799, 1889998897999,
      1889998999969, 1889999889889, 1897999899889, 1898989997998, 1898998899979, 1898998989898,
      1898999789899, 1899789998998, 1899889987999, 1899898979899, 1899899999599, 1899978979999,
      1899979999699, 1899988898899, 1899989989978, 1899997989988, 1899998789989, 1899999998797,
      1949999899999, 1969998997999, 1969999989889, 1977999999889, 1978998999979, 1978999889899,
      1979988998899, 1979998889989, 1986999899899, 1987998899989, 1988989989988, 1988997989998,
      1988998789999, 1989889979989, 1989897979999, 1989898999699, 1989899898889, 1989978999799,
      1989979898989, 1989987898999, 1989989879998, 1989998998897, 1989999798898, 1989999949999,
      1996989999988, 1996997999998, 1996998799999, 1997889989989, 1997897989999, 1997989889998,
      1997999959999, 1998889879999, 1998898998898, 1998899798899, 1998978998998, 1998979798999,
      1998989995999, 1998998987899, 1998999979789, 1998999989986, 1999698999898, 1999699799899,
      1999778999998, 1999779799999, 1999789996999, 1999798988899, 1999878988999, 1999889899789,
      1999889998978, 1999897899799, 1999897998988, 1999898798989, 1999899979987, 1999969899889,
      1999977899899, 1999988999797, 1999989799798, 1999989898987, 1999989987979, 1999997898997,
      1999997987989])
  | 104 => (12, [
      1898999999888, 1899999998888, 1998999899888, 1999999898888, 1999999999976, 2799999999896,
      2898989999888, 2899989998888, 2899999899896, 2988999999968, 2989898999888, 2989999998968,
      2998899999896, 2998989899888, 2998999989968, 2999898989888, 2999899998896, 2999989898888,
      2999989999976, 2999997999968, 2999999799896, 2999999988968, 3699999999968, 3788999999888,
      3789999998888, 3798999989888, 3799989999896, 3799997999888, 3799999899968, 3799999988888,
      3888999899888, 3889999898888, 3889999999976, 3898899999968, 3898979999888, 3898999889888,
      3899798999888, 3899899998968, 3899979998888, 3899989899896, 3899997899888, 3899998999688,
      3899999799968, 3899999888888, 3899999989976, 3969998999888, 3978999999896, 3979998989888,
      3979999998896, 3987899999888, 3988899998888, 3988989999968, 3988999799888, 3988999989896,
      3989888999888, 3989899997888, 3989989998968, 3989997999896, 3989998979888, 3989999798888,
      3989999899976, 3989999988896, 3997899989888, 3997998999968, 3998889999896, 3998897999888,
      3998899899968, 3998899988888, 3998979899888, 3998989989968, 3998998998968, 3998999789888,
      3998999979896, 3999599999888, 3999798899888, 3999799999688, 3999888989888, 3999889998896,
      3999897998888, 3999899898968, 3999899987888, 3999979898888, 3999979999976, 3999987999968,
      3999989799896, 3999989988968, 3999997799888, 3999997989896, 3999998899688, 3999998969888,
      3999998997968, 3999999699968, 3999999788888, 3999999889976, 3999999978896, 3999999999488,
      4499999999888, 4599999899888, 4689999999896, 4698899999888, 4699899998888, 4699989999968,
      4699999799888, 4699999989896])
  | 105 => (12, [
      3889999999995, 3899999989995, 3989999899995, 3998989999995, 3998999999985, 3999989998995,
      3999997999995, 3999999889995, 3999999998985, 4799998999995, 4889899999995, 4889999999895,
      4899899989995, 4899979999995, 4899989999985, 4899998899995, 4899999989895, 4899999999975,
      4979989999995, 4979999999985, 4988998999995, 4989899899995, 4989989989995, 4989998998995,
      4989999899895, 4989999989985, 4996999999995, 4997999998995, 4998889999995, 4998899999985,
      4998989999895, 4998998989995, 4998999997995, 4998999999885, 4999889998995, 4999897999995,
      4999899889995, 4999899998985, 4999979899995, 4999989899985, 4999989979995, 4999989998895,
      4999997999895, 4999998799995, 4999998988995, 4999999889895, 4999999899975, 4999999979985,
      4999999996995, 4999999998885, 5599999999995, 5699999899995, 5788999999995, 5789999998995,
      5798999989995, 5799898999995, 5799998999895, 5799999799995, 5799999988995, 5888999899995,
      5889799999995, 5889899999895, 5889988999995, 5889998999985, 5889999898995, 5889999999795,
      5897989999995, 5897999999985, 5898989998995, 5898997999995, 5898999889995, 5898999998985,
      5899799989995, 5899879999995, 5899889999985, 5899898899995, 5899899989895, 5899899999975,
      5899979999895, 5899988989995, 5899989997995, 5899989999885, 5899997998995, 5899998899895,
      5899998989985, 5899999699995, 5899999888995, 5899999989795, 5899999997985, 5899999999875,
      5969998999995, 5977999999995, 5978999998995, 5979889999995, 5979899999985, 5979989999895,
      5979998989995, 5979999997995, 5979999999885, 5987999989995, 5988898999995, 5988998999895,
      5988999799995, 5988999988995, 5989799899995])
  | 106 => (12, [
      1998998999998, 2888999999998, 2899998999898, 2989999979998, 2998989998998, 2998998999988,
      2999997899998, 2999999998798, 3789999999898, 3799988999998, 3888999999988, 3889998899998,
      3898999889998, 3899899988998, 3899989998898, 3899998999888, 3989999898898, 3989999979988,
      3996989999998, 3997999999798, 3998897999998, 3998989998988, 3998998999978, 3999789989998,
      3999879999898, 3999899699998, 3999988898998, 3999997899988, 3999998998996, 3999999869998,
      3999999998788, 4689989999998, 4779999899998, 4789999999888, 4799699999998, 4799979998998,
      4799988999988, 4799999889898, 4888898999998, 4888999999978, 4889989898998, 4889998899988,
      4889999998996, 4897899989998, 4897989999898, 4898998997998, 4898999889988, 4898999999698,
      4899869999998, 4899897999898, 4899899988988, 4899989998888, 4899998789998, 4899998999878,
      4959999999898, 4969988999998, 4978989989998, 4979999798998, 4979999989798, 4987999899898,
      4988899998898, 4989879899998, 4989889999996, 4989898979998, 4989988989898, 4989999898888,
      4989999979978, 4996989999988, 4997988899998, 4997998999996, 4997999999788, 4998799799998,
      4998888998998, 4998897999988, 4998899969998, 4998989979898, 4998989998978, 4998998899798,
      4998998999968, 4998999996898, 4999699898998, 4999789989988, 4999879999888, 4999896899998,
      4999898998798, 4999899699988, 4999977989998, 4999979897998, 4999988898988, 4999989997996,
      4999997899978, 4999998977998, 4999998998986, 4999999788898, 4999999869988, 4999999979698,
      4999999998778, 5689989999988, 5699989889998, 5699997998998, 5699999989996, 5778899999998,
      5779999899988, 5788999997998, 5789898999898, 5789999789998])
  | 107 => (12, [
      1999989899999, 2899999998899, 2998998998999, 2999987999999, 2999989899998, 2999999998979,
      3799989999989, 3799999889999, 3879899999999, 3898899989999, 3899999998898, 3979999997999,
      3989989899989, 3989999789999, 3998998998998, 3998999987999, 3999889799999, 3999987999998,
      3999988988999, 3999989899997, 3999999899789, 3999999998978, 4799989999988, 4799997989999,
      4799999889998, 4879899999998, 4889999969999, 4889999998889, 4897999899899, 4898899989998,
      4899889979999, 4899899898899, 4899998798999, 4899999998897, 4979999997998, 4988979998999,
      4988998998989, 4989898989899, 4989968999999, 4989987999989, 4989989899988, 4989997889999,
      4989999789998, 4989999998969, 4996899999899, 4996998899999, 4997999899979, 4998799998899,
      4998898898999, 4998989998799, 4998998998997, 4998999987998, 4999598999999, 4999788999899,
      4999887899999, 4999889799998, 4999899898979, 4999978999799, 4999987999997, 4999988988998,
      4999989899996, 4999989977999, 4999997999789, 4999999896899, 4999999899788, 4999999998977,
      5599999989989, 5689799999999, 5689989999899, 5699999999699, 5787999998999, 5788988999999,
      5789899997999, 5789989999979, 5789999889989, 5798998999799, 5799889899989, 5799899789999,
      5799989999987, 5799997989998, 5799998978999, 5799999889997, 5799999999779, 5869899999989,
      5879799899999, 5879899999997, 5879989899899, 5888899989989, 5889999899699, 5889999969998,
      5889999995999, 5889999998888, 5897997999899, 5897999899898, 5898789999989, 5898799889999,
      5898899989997, 5898979999889, 5898989889899, 5898998999879, 5899889979998, 5899897998899,
      5899899898898, 5899989897989, 5899996898999, 5899998798998, 5899999787999])
  | 108 => (12, [
      2999999999988, 3899999999988, 3999899999988, 3999999899988, 3999999999888, 3999999999996,
      4799999999988, 4899899999988, 4899999899988, 4899999999888, 4899999999996, 4988999999988,
      4989998999988, 4989999998988, 4998989999988, 4998999989988, 4999799999988, 4999899899988,
      4999899999888, 4999899999996, 4999988999988, 4999989998988, 4999998989988, 4999999799988,
      4999999899888, 4999999899996, 4999999988988, 4999999999788, 4999999999896, 5699999999988,
      5799899999988, 5799999899988, 5799999999888, 5799999999996, 5888999999988, 5889998999988,
      5889999998988, 5898989999988, 5898999989988, 5899799999988, 5899899899988, 5899899999888,
      5899899999996, 5899988999988, 5899989998988, 5899998989988, 5899999799988, 5899999899888,
      5899999899996, 5899999988988, 5899999999788, 5899999999896, 5969999999988, 5979989999988,
      5979999989988, 5988899999988, 5988999899988, 5988999999888, 5988999999996, 5989898999988,
      5989899998988, 5989979999988, 5989989989988, 5989998899988, 5989998999888, 5989998999996,
      5989999898988, 5989999979988, 5989999998888, 5989999998996, 5989999999968, 5996999999988,
      5997998999988, 5997999998988, 5998889999988, 5998899989988, 5998989899988, 5998989999888,
      5998989999996, 5998997999988, 5998998998988, 5998999889988, 5998999989888, 5998999989996,
      5998999997988, 5999699999988, 5999799899988, 5999799999888, 5999799999996, 5999888999988,
      5999889998988, 5999898989988, 5999899799988, 5999899899888, 5999899899996, 5999899988988,
      5999899999788, 5999899999896, 5999969999988, 5999979989988, 5999988899988, 5999988999888,
      5999988999996, 5999989898988, 5999989979988, 5999989998888, 5999989998996, 5999989999968])
  | 109 => (12, [
      3999899899999, 3999997999999, 4799998999999, 4989899998999, 4999899899998, 4999997999998,
      5599999999999, 5799998999998, 5898998989999, 5899979989999, 5899989799999, 5979899999899,
      5989899998998, 5989899999979, 5998899899989, 5998997999989, 5999899899997, 5999978999989,
      5999989898899, 5999989996999, 5999997999997, 6599999999998, 6698999989999, 6798998999989,
      6799979999989, 6799998999997, 6869899999999, 6889989898999, 6898998989998, 6899799898999,
      6899897998999, 6899898979999, 6899979989998, 6899989799998, 6967999999999, 6979899999898,
      6988899998989, 6989899998997, 6989899999978, 6989989889989, 6989989899799, 6989989997899,
      6989999699989, 6997899898999, 6997997998999, 6997998979999, 6998899899988, 6998978998999,
      6998979979999, 6998989789999, 6998997999988, 6998999599999, 6999799889989, 6999799899799,
      6999799997899, 6999897989989, 6999897999799, 6999899899996, 6999959998999, 6999978999988,
      6999989898898, 6999989899879, 6999989996998, 6999989997979, 6999997999996, 7598999999989,
      7599999999997, 7698999989998, 7699898998999, 7699899979999, 7797998998999, 7797999979999,
      7798979998999, 7798998999988, 7799898989989, 7799898999799, 7799979999988, 7799998999996,
      7869899999998, 7879989899899, 7879989997999, 7889799899899, 7889799997999, 7889897999899,
      7889989898998, 7889989899979, 7897998989989, 7897998999799, 7898979989989, 7898979999799,
      7898989799989, 7898998989997, 7899799898998, 7899799899979, 7899897998998, 7899897999979,
      7899898979998, 7899979989997, 7899989799997, 7967999999998, 7968899989999, 7969988899999,
      7978899999889, 7979798899999, 7979896999999, 7979899999897, 7979989988989, 7979989998799,
      7979999798989])
  | 110 => (14, [
      390989999999990, 390999899999990, 390999998999990, 390999999989990, 390999999999890,
      391979999999990, 391989899999990, 391989998999990, 391989999989990, 391989999999890,
      391999799999990, 391999898999990, 391999899989990, 391999899999890, 391999997999990,
      391999998989990, 391999998999890, 391999999979990, 391999999989890, 391999999999790,
      392969999999990, 392979899999990, 392979998999990, 392979999989990, 392979999999890,
      392989799999990, 392989898999990, 392989899989990, 392989899999890, 392989997999990,
      392989998989990, 392989998999890, 392989999979990, 392989999989890, 392989999999790,
      392999699999990, 392999798999990, 392999799989990, 392999799999890, 392999897999990,
      392999898989990, 392999898999890, 392999899979990, 392999899989890, 392999899999790,
      392999996999990, 392999997989990, 392999997999890, 392999998979990, 392999998989890,
      392999998999790, 392999999969990, 392999999979890, 392999999989790, 392999999999690,
      393959999999990, 393969899999990, 393969998999990, 393969999989990, 393969999999890,
      393979799999990, 393979898999990, 393979899989990, 393979899999890, 393979997999990,
      393979998989990, 393979998999890, 393979999979990, 393979999989890, 393979999999790,
      393989699999990, 393989798999990, 393989799989990, 393989799999890, 393989897999990,
      393989898989990, 393989898999890, 393989899979990, 393989899989890, 393989899999790,
      393989996999990, 393989997989990, 393989997999890, 393989998979990, 393989998989890,
      393989998999790, 393989999969990, 393989999979890, 393989999989790, 393989999999690,
      393999599999990, 393999698999990, 393999699989990, 393999699999890, 393999797999990,
      393999798989990, 393999798999890, 393999799979990, 393999799989890, 393999799999790,
      393999896999990, 393999897989990, 393999897999890, 393999898979990, 393999898989890,
      393999898999790, 393999899969990, 393999899979890, 393999899989790, 393999899999690])
  | 111 => (12, [
      8976999999999, 8977998999999, 8977999998999, 8977999999998, 8978997999999, 8978998998999,
      8978998999998, 8978999997999, 8978999998998, 8978999999997, 8979996999999, 8979997998999,
      8979997999998, 8979998997999, 8979998998998, 8979998999997, 8979999996999, 8979999997998,
      8979999998997, 8979999999996, 8986989999999, 8986999989999, 8986999999989, 8987988999999,
      8987989998999, 8987989999998, 8987998989999, 8987998999989, 8987999988999, 8987999989998,
      8987999998989, 8987999999988, 8988987999999, 8988988998999, 8988988999998, 8988989997999,
      8988989998998, 8988989999997, 8988997989999, 8988997999989, 8988998988999, 8988998989998,
      8988998998989, 8988998999988, 8988999987999, 8988999988998, 8988999989997, 8988999997989,
      8988999998988, 8988999999987, 8989986999999, 8989987998999, 8989987999998, 8989988997999,
      8989988998998, 8989988999997, 8989989996999, 8989989997998, 8989989998997, 8989989999996,
      8989996989999, 8989996999989, 8989997988999, 8989997989998, 8989997998989, 8989997999988,
      8989998987999, 8989998988998, 8989998989997, 8989998997989, 8989998998988, 8989998999987,
      8989999986999, 8989999987998, 8989999988997, 8989999989996, 8989999996989, 8989999997988,
      8989999998987, 8989999999986, 8996979999999, 8996989989999, 8996989999989, 8996999979999,
      8996999989989, 8996999999979, 8997978999999, 8997979998999, 8997979999998, 8997988989999,
      8997988999989, 8997989988999, 8997989989998, 8997989998989, 8997989999988, 8997998979999,
      8997998989989, 8997998999979, 8997999978999, 8997999979998, 8997999988989, 8997999989988,
      8997999998979, 8997999999978, 8998977999999, 8998978998999, 8998978999998, 8998979997999,
      8998979998998, 8998979999997, 8998987989999])
  | 112 => (13, [
      18899989999888, 18979999999888, 18989999989888, 18989999999968, 18998899999888, 18999989899888,
      18999999979888, 18999999989968, 19798999999888, 19898999899888, 19899799999888, 19899988999888,
      19979998999888, 19987999999888, 19989889999888, 19989998989888, 19989998999968, 19989999997888,
      19989999998896, 19997999989888, 19997999999968, 19998898999888, 19998999799888, 19999799899888,
      19999889989888, 19999889999968, 19999969999888, 19999988899888, 19999998979888, 19999998989968,
      19999999987888, 19999999988896, 19999999997968, 19999999998976, 19999999999984, 26899999999888,
      26999999899888, 27899998999888, 27989899999888, 27999899989888, 27999899999968, 27999979999888,
      27999998899888, 28789999999888, 28799999989888, 28799999999968, 28889999899888, 28898989999888,
      28899997999888, 28899999889888, 28899999899968, 28978999999888, 28988999989888, 28988999999968,
      28989898999888, 28989999799888, 28997899999888, 28998989899888, 28998999979888, 28998999989968,
      28999789999888, 28999898989888, 28999898999968, 28999899997888, 28999899998896, 28999978999888,
      28999997899888, 28999999789888, 28999999799968, 29789998999888, 29797999999888, 29799889999888,
      29799998989888, 29799998999968, 29799999997888, 29799999998896, 29879899999888, 29889899989888,
      29889899999968, 29889979999888, 29889998899888, 29897999899888, 29898799999888, 29898988999888,
      29899889899888, 29899899979888, 29899899989968, 29899979989888, 29899979999968, 29899996999888,
      29899998889888, 29899998899968, 29899999897888, 29899999898896, 29899999998688, 29899999999696,
      29969989999888, 29978998999888, 29979899899888, 29979989989888, 29979989999968, 29986999999888,
      29988889999888, 29988998989888, 29988998999968, 29988999997888, 29988999998896, 29989897999888,
      29989899889888, 29989899899968, 29989979899888, 29989989979888])
  | 113 => (13, [
      17889998999999, 17989999999799, 18898999989899, 18899879999999, 18899998988999, 18899999999897,
      18987999998999, 18989999898989, 18997989989999, 18998799999989, 18998899899899, 18998989999997,
      18998999989988, 18999898898999, 18999979899998, 18999989889989, 18999999988799, 18999999998969,
      18999999999986, 19699899998999, 19799999898998, 19879989999998, 19879999989989, 19889898989999,
      19899889997999, 19899988999898, 19899997799999, 19899998989889, 19977899999999, 19979899899989,
      19979999799899, 19987999999889, 19988998998989, 19989798899999, 19989899989799, 19989899999969,
      19989998889998, 19989999899879, 19997898999899, 19997999987999, 19998897998999, 19998978999998,
      19998988989989, 19998999698999, 19998999997997, 19999798999979, 19999898899889, 19999968899999,
      19999988999987, 19999989897998, 19999989999698, 19999995999998, 19999998799799, 19999998989978,
      19999999887989, 19999999989689, 19999999999859, 26899989999989, 26999999979899, 27889998999998,
      27899999997989, 27989999999798, 28788999899999, 28798999999979, 28889899998989, 28889987999999,
      28889999898899, 28898799999899, 28898999989898, 28899798998999, 28899879999998, 28899889989989,
      28899989889899, 28899998988998, 28899999998879, 28899999999896, 28969989999899, 28987999998998,
      28988989898999, 28989988999799, 28989999779999, 28989999898988, 28997789999999, 28997989989998,
      28997999979989, 28998799999988, 28998899899898, 28998979889999, 28998989998979, 28998989999996,
      28998999989987, 28999789899989, 28999799998799, 28999889799899, 28999898898998, 28999899969899,
      28999979899997, 28999989889988, 28999996889999, 28999999879979, 28999999988798, 28999999998968,
      28999999999985, 29699899998998, 29699997989999, 29779999989899, 29787998999999, 29789998899989,
      29798999888999, 29799897899999, 29799998989799, 29799998999969, 29799999599999])
  | 114 => (13, [
      18899999998998, 18989899999998, 18999988999998, 19799999999898, 19889999999988, 19979989999998,
      19988999989998, 19989999997998, 19998799999998, 19998999898998, 19998999999888, 19999898999898,
      19999899989988, 19999979899998, 19999989988998, 19999996999998, 19999998998988, 19999999889898,
      19999999998996, 26999989999998, 27999899999898, 27999997999998, 27999999998988, 28889999989998,
      28899799999998, 28899999898998, 28899999999888, 28979998999998, 28989899899998, 28989989999898,
      28989999999978, 28997999998998, 28998979999998, 28998999989898, 28999899979998, 28999988899998,
      28999998988998, 28999999997898, 29788999999998, 29799899999988, 29799989998998, 29799999899898,
      29889889999998, 29889999899988, 29897999999898, 29898899989998, 29898998998998, 29899899997998,
      29899978999998, 29899998989898, 29899999979988, 29899999998798, 29959999999998, 29979989899998,
      29979999988998, 29987999999988, 29988898999998, 29988999889998, 29989799998998, 29989899999798,
      29989989979998, 29989997999898, 29989998989988, 29989999897998, 29989999989996, 29989999998888,
      29998799899998, 29998889999898, 29998899999978, 29998987999998, 29998989998988, 29998999798998,
      29998999899888, 29998999969998, 29999789989998, 29999798999988, 29999799999996, 29999888998998,
      29999898899898, 29999899889988, 29999969999988, 29999979799998, 29999988999798, 29999989888998,
      29999989989888, 29999996899998, 29999998898988, 29999998999878, 29999999789898, 29999999898996,
      29999999977998, 29999999989968, 29999999999886, 35999998999998, 36979999999998, 36999989899998,
      36999999988998, 37898999998998, 37899979999998, 37899999989898, 37988899999998, 37989998999898,
      37989999989988, 37998988999998, 37999799999988, 37999889998998, 37999899899898, 37999989999798,
      37999997899998, 37999999898988, 37999999999878, 38689999999998, 38798999999898, 38799899989998])
  | 115 => (13, [
      29999999999995, 39999999989995, 49899989999995, 49988999999995, 49999899998995, 49999999979995,
      58899999899995, 58989899999995, 58999999999885, 59799999999985, 59879999999995, 59899989989995,
      59988999989995, 59989999799995, 59997989999995, 59999899899985, 59999899988995, 59999988998995,
      59999997899995, 59999999969995, 59999999998975, 66999999999985, 68899998999895, 68899999889995,
      68989899989995, 68989988999995, 68989999999975, 68997999899995, 68998889999995, 68998998999985,
      68998999999795, 68999979999895, 68999989997995, 68999998898995, 68999999989885, 69699998999995,
      69798999999895, 69799979999995, 69799999989985, 69879999989995, 69888989999995, 69897999999985,
      69898999898995, 69899889998995, 69899898899995, 69899989979995, 69899998998985, 69899999998795,
      69977999999995, 69979998998995, 69988899998995, 69988999979995, 69989798999995, 69989989998895,
      69989998899895, 69989999789995, 69989999996995, 69997989989995, 69998699999995, 69998899899895,
      69998989799995, 69998999998885, 69999789999895, 69999799997995, 69999879899995, 69999898999885,
      69999899889985, 69999899978995, 69999899999695, 69999979998985, 69999988899985, 69999988988995,
      69999989899795, 69999996999895, 69999997889995, 69999999897895, 69999999899965, 69999999959995,
      69999999988975, 76899998999995, 76998999999895, 76999979999995, 76999999989985, 77798999999995,
      77899999998895, 77989989998995, 77989998899995, 77998899899995, 77998999998985, 77999789999995,
      77999898999985, 77999899999795, 77999989899895, 77999996999995, 77999999897995, 78699999998995,
      78799899999895, 78799989899995, 78888999899995, 78889889999995, 78889998999985, 78889999999795,
      78898899999985, 78898997999995, 78899899898995, 78899989999885, 78899998989895, 78899999879995,
      78899999997985, 78969998999995, 78978899999995, 78979989999895, 78979999997995, 78988999999885,
      78989799998995])
  | 116 => (13, [
      29999999999888, 39899899999988, 39989999999996, 39999999998888, 48999799999988, 48999999899888,
      49799999899988, 49898999999996, 49899899998988, 49899988999988, 49988989999988, 49989998999888,
      49989999998996, 49999899799988, 49999899989996, 49999998979988, 49999999997888, 49999999999976,
      56999999989988, 57899999999888, 57999997999988, 58699999999988, 58899899899988, 58989999899996,
      58998899999996, 58998998989988, 58999799998988, 58999888999988, 58999999898888, 59799999898988,
      59889898999988, 59897989999988, 59898998999888, 59898999998996, 59899899997988, 59899988998988,
      59899999699988, 59899999889996, 59969999899988, 59978899999988, 59979998999996, 59987999999888,
      59988989998988, 59989989889988, 59989998998888, 59989999997996, 59997999979988, 59998889989988,
      59998989999968, 59998996999988, 59998999799996, 59999779999988, 59999799999896, 59999898989888,
      59999899798988, 59999899988996, 59999979899888, 59999988799988, 59999988989996, 59999998978988,
      59999998999868, 59999999899796, 59999999996888, 59999999998976, 65998999999988, 66999899999888,
      66999989999996, 66999999988988, 67799899999988, 67889999999996, 67899999998888, 67979989999988,
      67997998999988, 67999799899988, 67999979989988, 67999997998988, 67999999799888, 67999999989896,
      68699999998988, 68799999799988, 68799999989996, 68869999999988, 68889989989988, 68898999899996,
      68899899898988, 68899979999888, 68899988899988, 68899999999796, 68979999989888, 68988989899988,
      68989798999988, 68989989999788, 68989998899888, 68989999898996, 68989999969988, 68996999989988,
      68997889999988, 68998898999888, 68998899998996, 68998988999996, 68998998988988, 68999799997988,
      68999888998988, 68999899699988, 68999899889996, 68999977999988, 68999989979888, 68999997999896,
      68999998879988, 68999999897888, 68999999899976, 69699979999988, 69699999999896, 69779999989988,
      69789989999888, 69789998899988])
  | 117 => (13, [
      29899989999999, 29899999999989, 29999989899999, 29999999899989, 38998989999999, 38998999999989,
      38999989998999, 38999999998989, 39879999999999, 39889999989999, 39899889999999, 39899899999989,
      39899989999899, 39899999979999, 39899999999889, 39979999899999, 39989979999999, 39989989999989,
      39989999889999, 39989999999979, 39996999999999, 39997999998999, 39998988999999, 39998989999998,
      39998998999989, 39998999997999, 39998999999988, 39999889899999, 39999899899989, 39999979989999,
      39999988998999, 39999989899899, 39999989989989, 39999989998998, 39999998998989, 39999999879999,
      39999999899889, 39999999989979, 39999999996999, 39999999998988, 46989999999999, 46999999989999,
      47989998999999, 47989999999998, 47999998989999, 47999999989998, 48799989999999, 48799999999989,
      48899989899999, 48899999899989, 48978999999999, 48979999998999, 48988999989999, 48989997999999,
      48989998999998, 48989999988999, 48989999999997, 48998889999999, 48998899999989, 48998989999899,
      48998999979999, 48998999999889, 48999889998999, 48999899998989, 48999989799999, 48999989998899,
      48999997989999, 48999998989998, 48999999799989, 48999999978999, 48999999989997, 48999999998889,
      49797999999999, 49798999998999, 49799988999999, 49799989999998, 49799998999989, 49799999997999,
      49799999999988, 49879899999999, 49879999999899, 49889899989999, 49889999989899, 49897999899999,
      49898999898999, 49899789999999, 49899799999989, 49899889999899, 49899899979999, 49899899999889,
      49899988899999, 49899989899998, 49899989999799, 49899998899989, 49899999897999, 49899999899988,
      49899999979899, 49899999999789, 49969989999999, 49969999999989, 49978998999999, 49978999999998,
      49979899899999, 49979989989999, 49979998998999, 49979999899899, 49979999989989, 49979999998998,
      49988998989999, 49988999989998, 49989879999999, 49989889999989, 49989899889999, 49989899999979,
      49989979999899, 49989989979999, 49989989999889])
  | 118 => (13, [
      49989999998998, 58999899899998, 59899997999998, 59979999999898, 59989999998988, 59999979989998,
      59999998999798, 67988999999998, 68899998998998, 68979999989998, 68997899999998, 68999899899988,
      68999998989898, 68999999998798, 69798999999898, 69889979999998, 69899889999898, 69899997999988,
      69899999969998, 69979999898998, 69979999999888, 69988899989998, 69989899999996, 69989999998978,
      69998988989998, 69998989998898, 69999699998998, 69999896999998, 69999979989988, 69999988999996,
      69999997889998, 69999998898898, 69999998999788, 76899989999998, 77899999997998, 77988999999988,
      77999989899898, 77999998979998, 77999999988898, 78798999989998, 78799999999996, 78869999999998,
      78889998999898, 78899889989998, 78899998998988, 78979999989988, 78989899799998, 78989999999698,
      78997899999988, 78998979899998, 78998989988998, 78999897998998, 78999899899978, 78999988799998,
      78999989998996, 78999998888998, 78999998989888, 78999999897898, 78999999998788, 79699899899998,
      79789999979998, 79798999898998, 79798999999888, 79878899999998, 79888988999998, 79889979999988,
      79889997899998, 79898898999898, 79898999889898, 79899889898998, 79899889999888, 79899899987998,
      79899997999978, 79899999899896, 79899999969988, 79969999899898, 79977999998998, 79979789999998,
      79979999898988, 79979999999878, 79988899989988, 79988989999798, 79989699999898, 79989878999998,
      79989899999986, 79989979889998, 79989989978998, 79989998899798, 79989999998968, 79997997989998,
      79997998998898, 79998799799998, 79998899999698, 79998988989988, 79998989897998, 79998989998888,
      79998997999996, 79998999986998, 79999699998988, 79999788999898, 79999889889898, 79999896999988,
      79999898969998, 79999899978898, 79999967999998, 79999979989978, 79999988999986, 79999997889988,
      79999998797998, 79999998898888, 79999998999778, 79999999859998, 79999999996996, 86898998999998,
      86899989999988, 86989799999998, 86998999999798, 86999888999998])
  | 119 => (13, [
      58998999999998, 59899999988999, 59989998999989, 59999999997989, 68989999998998, 68999897999999,
      68999989998899, 68999999999897, 69699999989999, 69799999998989, 69889898999999, 69899899997999,
      69996998999999, 69998989988999, 69998999989997, 69999879989999, 69999899899889, 69999979999979,
      69999988899989, 69999997799999, 76989999999899, 77899998999998, 77899999889999, 77988999989999,
      77997899999999, 77999999898989, 78789999999998, 78799989999899, 78899999979899, 78979899899999,
      78997999799999, 78998999899799, 78999799999988, 78999989898998, 78999999899996, 78999999988889,
      78999999999599, 79599999999989, 79699899998999, 79798989989999, 79898989998989, 79898998898999,
      79898999969999, 79898999999987, 79899799899899, 79899879999989, 79899888899999, 79899995999999,
      79899998998799, 79979899989899, 79979988989999, 79979999699999, 79979999999879, 79987998998999,
      79988799999899, 79988888999999, 79989959999999, 79989989987999, 79989999988997, 79997998999898,
      79997999889899, 79997999996999, 79998889997999, 79998899998997, 79998999978989, 79998999989699,
      79999598999999, 79999779998999, 79999789999997, 79999889979989, 79999897989998, 79999898879999,
      79999899799988, 79999989988898, 79999989989969, 79999997999978, 79999998889979, 79999999989896,
      86989999899998, 86998998999989, 86999989899899, 87799999899989, 87888999999989, 87899899898999,
      87979999988999, 87988899998999, 87989789999999, 87989999989898, 87998899999898, 87998988999998,
      87998989889999, 87999989989799, 88799989899998, 88799999989889, 88888989999998, 88897997999999,
      88898979999899, 88899699999998, 88899899988899, 88899988988999, 88899998989997, 88899999698999,
      88899999879998, 88899999998879, 88959999999989, 88988999798999, 88988999979998, 88989889799999,
      88989898999889, 88989987999989, 88989996899999, 88989999898799, 88997899989998, 88997999999978,
      88998989979899, 88998999799898, 88999899997889, 88999988997989, 88999997897999])
  | 120 => (14, [
      599999999999880, 689999999999880, 698999999999880, 699899999999880, 699989999999880,
      699998999999880, 699999899999880, 699999989999880, 699999998999880, 699999999899880,
      699999999989880, 699999999998880, 699999999999960, 779999999999880, 788999999999880,
      789899999999880, 789989999999880, 789998999999880, 789999899999880, 789999989999880,
      789999998999880, 789999999899880, 789999999989880, 789999999998880, 789999999999960,
      797999999999880, 798899999999880, 798989999999880, 798998999999880, 798999899999880,
      798999989999880, 798999998999880, 798999999899880, 798999999989880, 798999999998880,
      798999999999960, 799799999999880, 799889999999880, 799898999999880, 799899899999880,
      799899989999880, 799899998999880, 799899999899880, 799899999989880, 799899999998880,
      799899999999960, 799979999999880, 799988999999880, 799989899999880, 799989989999880,
      799989998999880, 799989999899880, 799989999989880, 799989999998880, 799989999999960,
      799997999999880, 799998899999880, 799998989999880, 799998998999880, 799998999899880,
      799998999989880, 799998999998880, 799998999999960, 799999799999880, 799999889999880,
      799999898999880, 799999899899880, 799999899989880, 799999899998880, 799999899999960,
      799999979999880, 799999988999880, 799999989899880, 799999989989880, 799999989998880,
      799999989999960, 799999997999880, 799999998899880, 799999998989880, 799999998998880,
      799999998999960, 799999999799880, 799999999889880, 799999999898880, 799999999899960,
      799999999979880, 799999999988880, 799999999989960, 799999999997880, 799999999998960,
      799999999999680, 869999999999880, 878999999999880, 879899999999880, 879989999999880,
      879998999999880, 879999899999880, 879999989999880, 879999998999880, 879999999899880,
      879999999989880, 879999999998880, 879999999999960, 887999999999880, 888899999999880,
      888989999999880, 888998999999880, 888999899999880, 888999989999880, 888999998999880,
      888999999899880, 888999999989880, 888999999998880, 888999999999960, 889799999999880,
      889889999999880, 889898999999880, 889899899999880, 889899989999880, 889899998999880])
  | 121 => (14, [
      329998999999999, 339799999999999, 349899999999979, 349998999998989, 349999989899989,
      349999989997999, 349999999798999, 359799999998989, 359898999899989, 359898999997999,
      359899979999989, 359899989898999, 359899999699999, 359997989999989, 359997999898999,
      359998979998999, 359998989799999, 359999969899999, 359999999999959, 369699999899989,
      369699999997999, 369798989999989, 369798999898999, 369799979998999, 369799989799999,
      369896999999989, 369897989998999, 369897999799999, 369898979899999, 369899959999999,
      369899999998969, 369995999998999, 369996989899999, 369997969999999, 369998999899969,
      369998999997979, 369999979999969, 369999989898979, 369999989996989, 369999999699979,
      369999999797989, 369999999895999, 379599989999989, 379599999898999, 379697999999989,
      379698989998999, 379698999799999, 379699979899999, 379796999998999, 379797989899999,
      379798969999999, 379799999899969, 379799999997979, 379895999899999, 379896979999999,
      379898989999969, 379898999898979, 379898999996989, 379899979998979, 379899989799979,
      379899989897989, 379899989995999, 379899999698989, 379899999796999, 379994989999999,
      379996999999969, 379997989998979, 379997999799979, 379997999897989, 379997999995999,
      379998979899979, 379998979997989, 379998989798989, 379998989896999, 379998999599989,
      379998999697999, 379999959999979, 379999969898989, 379999969996999, 379999979699989,
      379999979797999, 379999989598999, 379999999399999, 379999999998949, 389498999999989,
      389499989998999, 389499999799999, 389597999998999, 389598989899999, 389599969999999,
      389696999899999, 389697979999999, 389699989999969, 389699999898979, 389699999996989,
      389795989999999, 389797999999969, 389798989998979, 389798999799979, 389798999897989,
      389798999995999, 389799979899979, 389799979997989, 389799989798989, 389799989896999,
      389799999599989, 389799999697999, 389893999999999, 389896999998979, 389897989899979,
      389897989997989, 389897999798989, 389897999896999, 389898969999979, 389898979898989,
      389898979996999, 389898989699989, 389898989797999, 389898999598999, 389899959998989,
      389899969799989])
  | 122 => (14, [
      179999899989998, 189998998999898, 189999989889998, 189999989999798, 198898999899998,
      198989999998898, 198989999999996, 198999988998998, 198999999978998, 198999999989978,
      199789999998998, 199889889999998, 199889999799998, 199899799998998, 199899999889898,
      199899999999698, 199988989989998, 199989989998988, 199996999899998, 199998899988998,
      199998899999978, 199999689999998, 199999799799998, 199999898899988, 199999899997988,
      199999969989998, 199999997988998, 199999997999978, 259999999899998, 269988999999998,
      269999979999998, 279898998999998, 279899989999898, 279998999898998, 279999899989988,
      287998999899998, 288889999998998, 288989889999998, 288989999799998, 288999799998998,
      288999999889898, 288999999999698, 289799999889998, 289799999999798, 289987999998998,
      289989898989998, 289998899899898, 289998979998998, 289998998999888, 289999989889988,
      289999989999788, 289999997899898, 289999998997898, 289999998998996, 296889999999998,
      296999799999998, 297987999999998, 297998979999998, 297999998998898, 297999998999996,
      298799998998998, 298889899999898, 298898999899988, 298899888999998, 298899899979998,
      298899998799998, 298899999897998, 298978999899998, 298988999989898, 298989979899998,
      298989999998888, 298989999999986, 298998988989998, 298998999969998, 298999699999898,
      298999889898998, 298999979989898, 298999988998988, 298999999698998, 298999999978988,
      298999999989968, 299689899999998, 299788999989998, 299789999998988, 299799699999998,
      299799979989998, 299869999998998, 299889889999988, 299889999799988, 299897998998998,
      299898799989998, 299898989998898, 299898989999996, 299899799998988, 299899897989998,
      299899999889888, 299899999999688, 299969889999998, 299969999799998, 299979799998998,
      299979999889898, 299979999999698, 299987899999898, 299988989989988, 299988997999898,
      299989988889998, 299989988999798, 299989989987998, 299989989998978, 299989999869998,
      299989999979798, 299996999899988, 299997888999998, 299997899979998, 299997998799998,
      299997999897998, 299998879999898, 299998899988988, 299998899999968, 299998986999998,
      299998989799898, 299998997979998])
  | 123 => (14, [
      188799999999999, 188899998999999, 188899999999989, 188999997999999, 188999998999989,
      188999999999979, 189799989999999, 189799999999899, 189899988999999, 189899989999989,
      189899998999899, 189899999999889, 189999987999999, 189999988999989, 189999989999979,
      189999997999899, 189999998999889, 189999999999879, 198799899999999, 198799999998999,
      198899898999999, 198899899999989, 198899998998999, 198899999998989, 198999897999999,
      198999898999989, 198999899999979, 198999997998999, 198999998998989, 198999999998979,
      199799889999999, 199799899999899, 199799989998999, 199799999998899, 199869999999999,
      199879999899999, 199879999999998, 199889999799999, 199889999899998, 199889999999997,
      199899888999999, 199899889999989, 199899898999899, 199899899999889, 199899988998999,
      199899989998989, 199899998998899, 199899999699999, 199899999799998, 199899999899997,
      199899999998889, 199899999999996, 199969998999999, 199969999999989, 199979998899999,
      199979998999998, 199979999899989, 199979999999988, 199989998799999, 199989998899998,
      199989998999997, 199989999799989, 199989999899988, 199989999999987, 199999887999999,
      199999888999989, 199999889999979, 199999897999899, 199999898999889, 199999899999879,
      199999987998999, 199999988998989, 199999989998979, 199999997998899, 199999998699999,
      199999998799998, 199999998899997, 199999998998889, 199999998999996, 199999999699989,
      199999999799988, 199999999899987, 199999999998879, 199999999999986, 287799999999999,
      287899998999999, 287899999999989, 287999997999999, 287999998999989, 287999999999979,
      288799989999999, 288799999999899, 288899988999999, 288899989999989, 288899998999899,
      288899999999889, 288999987999999, 288999988999989, 288999989999979, 288999997999899,
      288999998999889, 288999999999879, 289799979999999, 289799989999899, 289799999999799,
      289899978999999, 289899979999989, 289899988999899, 289899989999889, 289899998999799,
      289899999999789, 289999977999999, 289999978999989, 289999979999979, 289999987999899,
      289999988999889, 289999989999879, 289999997999799, 289999998999789, 289999999999779,
      297799899999999, 297799999998999, 297899898999999])
  | 124 => (14, [
      289999999999996, 299997999999988, 299999899989988, 299999999899888, 389999999998996,
      398998989999988, 398999999979988, 399799998999988, 399888999999988, 399899899999888,
      399989997999988, 399997999998988, 399999899988988, 399999988989988, 399999989999968,
      399999999898888, 479989999899988, 479998899999988, 479999999999896, 488898999999988,
      488999997999988, 489899998989988, 489899999999968, 489988999989988, 489989889999988,
      489997999999888, 489999898999996, 489999899989888, 489999989799988, 489999999899788,
      489999999997996, 496989999999988, 497999979999988, 497999998999888, 498889989999988,
      498899998999996, 498899999989888, 498988999999996, 498989899899988, 498998799999988,
      498998989998988, 498999899999896, 498999999699988, 498999999978988, 499779999999988,
      499798999899988, 499799998998988, 499799999989996, 499888999998988, 499899899998888,
      499899969999988, 499899988999888, 499899997899988, 499969998999988, 499979989989988,
      499988989999888, 499988998899988, 499989997998988, 499989998989996, 499989999979888,
      499989999999976, 499997898999988, 499997999997988, 499998979999996, 499998989889988,
      499998998999896, 499998999989788, 499999798989988, 499999799999968, 499999879899988,
      499999889999788, 499999898899888, 499999899987988, 499999988988988, 499999989979996,
      499999989998968, 499999999869988, 499999999897888, 559999989999988, 568999999899988,
      578998999989988, 578999889999988, 579889899999988, 579899999799988, 579989999898988,
      579998899998988, 579998988999988, 579999998979988, 579999999989968, 579999999998896,
      585999999999988, 587899989999988, 587998999999996, 587999899899988, 588789999999988,
      588898999998988, 588979998999988, 588989989989988, 588998989999888, 588998998899988,
      588999997998988, 588999998989996, 588999999979888, 588999999999976, 589799979999988,
      589799998999888, 589879999989988, 589888999999888, 589898989999996, 589898999889988,
      589899889899988, 589899899999788, 589899998988988, 589899999979996, 589899999998968,
      589979899999996, 589988999988988, 589989699999988, 589989889998988, 589989978999988,
      589989997999888, 589989999799996, 589997999998888, 589998899899996])
  | 125 => (14, [
      699999999999875, 789999999999875, 798999999999875, 799899999999875, 799989999999875,
      799998999999875, 799999899999875, 799999989999875, 799999998999875, 799999999899875,
      799999999989875, 799999999998875, 879999999999875, 888999999999875, 889899999999875,
      889989999999875, 889998999999875, 889999899999875, 889999989999875, 889999998999875,
      889999999899875, 889999999989875, 889999999998875, 897999999999875, 898899999999875,
      898989999999875, 898998999999875, 898999899999875, 898999989999875, 898999998999875,
      898999999899875, 898999999989875, 898999999998875, 899799999999875, 899889999999875,
      899898999999875, 899899899999875, 899899989999875, 899899998999875, 899899999899875,
      899899999989875, 899899999998875, 899979999999875, 899988999999875, 899989899999875,
      899989989999875, 899989998999875, 899989999899875, 899989999989875, 899989999998875,
      899997999999875, 899998899999875, 899998989999875, 899998998999875, 899998999899875,
      899998999989875, 899998999998875, 899999799999875, 899999889999875, 899999898999875,
      899999899899875, 899999899989875, 899999899998875, 899999979999875, 899999988999875,
      899999989899875, 899999989989875, 899999989998875, 899999997999875, 899999998899875,
      899999998989875, 899999998998875, 899999999799875, 899999999889875, 899999999898875,
      899999999979875, 899999999988875, 899999999997875, 969999999999875, 978999999999875,
      979899999999875, 979989999999875, 979998999999875, 979999899999875, 979999989999875,
      979999998999875, 979999999899875, 979999999989875, 979999999998875, 987999999999875,
      988899999999875, 988989999999875, 988998999999875, 988999899999875, 988999989999875,
      988999998999875, 988999999899875, 988999999989875, 988999999998875, 989799999999875,
      989889999999875, 989898999999875, 989899899999875, 989899989999875, 989899998999875,
      989899999899875, 989899999989875, 989899999998875, 989979999999875, 989988999999875,
      989989899999875, 989989989999875, 989989998999875, 989989999899875, 989989999989875,
      989989999998875, 989997999999875, 989998899999875, 989998989999875, 989998998999875,
      989998999899875, 989998999989875, 989998999998875, 989999799999875, 989999889999875])
  | 126 => (14, [
      289999999999998, 299999989999998, 299999999999988, 389899999999998, 389999999899998,
      399899989999998, 399899999999988, 399979999999998, 399989999989998, 399998899999998,
      399998999999898, 399999899998998, 399999989899998, 399999999899988, 399999999979998,
      399999999998898, 488999899999998, 488999999999898, 489799999999998, 489899999899998,
      489988999999998, 489989999998998, 489998999989998, 489999898999998, 489999998999898,
      489999999799998, 489999999988998, 497989999999998, 497999999989998, 498989998999998,
      498997999999998, 498998999998998, 498999889999998, 498999899999988, 498999989999898,
      498999998989998, 498999999997998, 498999999999888, 499799989999998, 499799999999988,
      499879999999998, 499889999989998, 499898899999998, 499898999999898, 499899899998998,
      499899989899998, 499899999899988, 499899999979998, 499899999998898, 499979999899998,
      499988989999998, 499988999999988, 499989989998998, 499989997999998, 499989999889998,
      499989999998988, 499989999999996, 499997998999998, 499998899899998, 499998989989998,
      499998998998998, 499998999899898, 499998999989988, 499999699999998, 499999799999898,
      499999888999998, 499999898999988, 499999899898998, 499999899999798, 499999988999898,
      499999989799998, 499999989988998, 499999997989998, 499999998997998, 499999998999888,
      499999999799988, 499999999879998, 499999999898898, 499999999988988, 499999999989996,
      499999999999698, 569999899999998, 569999999999898, 578989999999998, 578999999989998,
      579989998999998, 579997999999998, 579998999998998, 579999889999998, 579999899999988,
      579999989999898, 579999998989998, 579999999997998, 579999999999888, 587998999999998,
      587999999998998, 588899899999998, 588899999999898, 588989989999998, 588989999999988,
      588998998999998, 588999899899998, 588999989989998, 588999998998998, 588999999899898,
      588999999989988, 589699999999998, 589799999899998, 589888999999998, 589889999998998,
      589898999989998, 589899898999998, 589899998999898, 589899999799998, 589899999988998,
      589988999899998, 589989799999998, 589989899999898, 589989988999998, 589989998999988,
      589989999898998, 589989999999798, 589997989999998, 589997999999988, 589998989998998,
      589998997999998])
  | 127 => (14, [
      299999989999999, 399999989999998, 498999999889999, 499999989999997, 499999998999979,
      579898999999999, 587899999999999, 598999899999799, 598999999889998, 598999999897999,
      599799999999799, 599889989989999, 599899898999899, 599899899799999, 599969999989999,
      599988999998989, 599998989898999, 599998997899999, 599999789998999, 599999797999999,
      599999899989889, 599999979999889, 599999989999996, 599999998999978, 678999999989899,
      679898999999998, 679899998989999, 679999999899979, 679999999979989, 687899999999998,
      688989899999899, 688998998999989, 689789999999899, 689889898999999, 689897899999999,
      689989899989989, 689989979999989, 689999889889999, 689999969899999, 696999998999989,
      697898899999999, 698698999999999, 698899999898989, 698899999978999, 698989998998899,
      698989999798999, 698997999998899, 698999899999798, 698999999889997, 698999999897998,
      699799999999798, 699888999999979, 699889989989998, 699889989997999, 699889997998999,
      699897998998999, 699898989899989, 699898989979999, 699899789999989, 699899898999898,
      699899899799998, 699969999989998, 699969999997999, 699978999899989, 699978999979999,
      699979799999989, 699988988999899, 699988989799999, 699988999998988, 699989789899999,
      699989998988989, 699996989999899, 699997999988989, 699998989898998, 699998997899998,
      699998999999689, 699999789998998, 699999797999998, 699999899989888, 699999899997889,
      699999979999888, 699999988888999, 699999989999995, 699999996889999, 699999998999977,
      699999999998959, 768989999989999, 769899899998999, 769999988999989, 778899889999999,
      778979899999999, 778999999989898, 778999999997899, 779699989999999, 779779999999999,
      779898999999997, 779899899899899, 779899998989998, 779899998997999, 779998989998899,
      779998997999899, 779998998799999, 779999798899999, 779999999899978, 779999999979988,
      779999999987989, 787899999999997, 787999989998899, 787999997999899, 787999998799999,
      788899988998999, 788899996999999, 788979998998999, 788987999998999, 788989899999898,
      788998899989899, 788998979999899, 788998998999988, 788999989988989, 788999997989989,
      788999999898799, 789789999999898, 789798999989899, 789889898999998, 789897899999998,
      789898898989999, 789898978999999])
  | 128 => (14, [
      699999999989888, 789999999989888, 798999999989888, 799899999989888, 799989999989888,
      799998999989888, 799999899989888, 799999989989888, 879999999989888, 888999999989888,
      889899999989888, 889989999989888, 889998999989888, 889999899989888, 889999989989888,
      897999999989888, 898899999989888, 898989999989888, 898998999989888, 898999899989888,
      898999989989888, 899799999989888, 899889999989888, 899898999989888, 899899899989888,
      899899989989888, 899979999989888, 899988999989888, 899989899989888, 899989989989888,
      899997999989888, 899998899989888, 899998989989888, 899999799989888, 899999889989888,
      899999979989888, 899999997989888, 899999998899968, 899999998997888, 899999999998976,
      969999999989888, 978999999989888, 979899999989888, 979989999989888, 979998999989888,
      979999899989888, 979999989989888, 987999999989888, 988899999989888, 988989999989888,
      988998999989888, 988999899989888, 988999989989888, 989799999989888, 989889999989888,
      989898999989888, 989899899989888, 989899989989888, 989979999989888, 989988999989888,
      989989899989888, 989989989989888, 989997999989888, 989998899989888, 989998989989888,
      989999799989888, 989999889989888, 989999979989888, 989999997989888, 989999998899968,
      989999998997888, 989999999998976, 996999999989888, 997899999989888, 997989999989888,
      997998999989888, 997999899989888, 997999989989888, 998799999989888, 998889999989888,
      998898999989888, 998899899989888, 998899989989888, 998979999989888, 998988999989888,
      998989899989888, 998989989989888, 998997999989888, 998998899989888, 998998989989888,
      998999799989888, 998999889989888, 998999979989888, 998999997989888, 998999998899968,
      998999998997888, 998999999998976, 999699999989888, 999789999989888, 999798999989888,
      999799899989888, 999799989989888, 999879999989888, 999888999989888, 999889899989888,
      999889989989888, 999897999989888, 999898899989888, 999898989989888, 999899799989888,
      999899889989888, 999899979989888, 999899997989888, 999899998899968, 999899998997888,
      999899999998976, 999969999989888, 999978999989888, 999979899989888, 999979989989888,
      999987999989888, 999988899989888, 999988989989888, 999989799989888, 999989889989888,
      999989979989888, 999989997989888, 999989998899968])
  | 129 => (14, [
      589999999989999, 598998999999999, 688999899999999, 689889999999999, 689999999989899,
      698998999999899, 698999979999999, 698999999998998, 699899899999998, 699998999899989,
      699998999988999, 699999889999989, 699999898989999, 699999987999999, 699999999996999,
      787999999999989, 788999899999899, 788999989899999, 789889999999899, 789979989999999,
      789998999999988, 789999899899989, 789999899988999, 789999988998999, 789999997899999,
      789999999989799, 797989999899999, 797999999979999, 798899999999988, 798969999999999,
      798989998998999, 798998899998999, 798998999999799, 798999798999999, 798999979999899,
      798999989999979, 798999998989989, 798999999989997, 798999999998898, 799799989998999,
      799799998899999, 799888999998999, 799889898999999, 799898799999999, 799898999989989,
      799899899999898, 799899989899998, 799899999699999, 799899999997989, 799988999899998,
      799989889999998, 799989899799999, 799996999999989, 799998999899889, 799998999979998,
      799998999988899, 799999889999889, 799999898989899, 799999899879999, 799999899999969,
      799999979899989, 799999979988999, 799999987999899, 799999988889999, 799999997999979,
      799999998999987, 799999999898988, 799999999987998, 799999999996899, 799999999999995,
      849999999999999, 869989999999989, 869998998999999, 878899998999999, 878999989999998,
      878999999799999, 879798999999999, 879979999899999, 879989999979999, 879998989989999,
      879999899999988, 879999989997999, 879999997999998, 879999998898999, 887989999999998,
      887999999999889, 888699999999999, 888899989989999, 888988999989999, 888989999997999,
      888997989999999, 888999799998999, 888999899999799, 888999989899899, 888999999899979,
      888999999988989, 889799998999998, 889799999898999, 889889899998999, 889889999999799,
      889899699999999, 889899899989989, 889899988999989, 889899989999997, 889899997989999,
      889899999799998, 889979989999899, 889979999999979, 889988998999989, 889988999999997,
      889989899899998, 889997899999989, 889997997999999, 889998999999888, 889999899899889,
      889999899979998, 889999899988899, 889999979999988, 889999988989998, 889999988998899,
      889999989799989, 889999989888999, 889999997899899, 889999998789999, 889999998998979,
      889999999989699, 889999999998987, 896999899989999, 896999988999999])
  | 130 => (15, [
      5989999999999990, 5999999989999990, 5999999999999980, 6989998999999990, 6989999999998990,
      6999998989999990, 6999998999999980, 6999999989998990, 6999999999998980, 7799989999999990,
      7799999999989990, 7899989899999990, 7899989999999890, 7899999899989990, 7899999999989890,
      7978999999999990, 7979999998999990, 7988999989999990, 7988999999999980, 7989997999999990,
      7989998999998990, 7989999988999990, 7989999998999980, 7989999999997990, 7998889999999990,
      7998899999989990, 7998989999899990, 7998999979999990, 7998999989999980, 7998999999889990,
      7998999999999970, 7999889998999990, 7999899998989990, 7999989799999990, 7999989899999890,
      7999989998899990, 7999989999999790, 7999997989999990, 7999997999999980, 7999998989998990,
      7999998999998980, 7999999799989990, 7999999899989890, 7999999978999990, 7999999988999980,
      7999999989997990, 7999999998889990, 7999999998999970, 7999999999989790, 7999999999997980,
      8797999999999990, 8798999998999990, 8799988999999990, 8799989999998990, 8799998999989990,
      8799999997999990, 8799999999988990, 8879899999999990, 8879999999899990, 8889899989999990,
      8889899999999980, 8889999989899990, 8889999999899980, 8897999899999990, 8897999999999890,
      8898999898999990, 8898999998999890, 8899789999999990, 8899799999989990, 8899889999899990,
      8899899979999990, 8899899989999980, 8899899999889990, 8899899999999970, 8899988899999990,
      8899988999999890, 8899989899998990, 8899989999799990, 8899989999998890, 8899998899989990,
      8899998999989890, 8899999897999990, 8899999899988990, 8899999979899990, 8899999989899980,
      8899999997999890, 8899999999789990, 8899999999899970, 8899999999988890, 8969989999999990,
      8969999999989990, 8978998999999990, 8978999999998990, 8979899899999990, 8979899999999890,
      8979989989999990, 8979989999999980, 8979998998999990, 8979999899899990, 8979999989989990,
      8979999998998990, 8979999999899890, 8979999999989980, 8988998989999990, 8988998999999980,
      8988999989998990, 8988999999998980, 8989879999999990, 8989889999989990, 8989899889999990,
      8989899899999980, 8989899989999890, 8989899999979990, 8989899999999880, 8989979999899990,
      8989989979999990, 8989989989999980, 8989989999889990, 8989989999999970, 8989996999999990,
      8989997999998990, 8989998988999990, 8989998998999980, 8989998999997990, 8989999889899990,
      8989999899899980, 8989999979989990, 8989999988998990, 8989999989899890, 8989999989989980])
  | _ => (0, [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem compactTable_ok (n : ℕ) (hn : 3 ≤ n) (h : n ≤ 130) :
    rowOK n (compactTable n) = true := by
  interval_cases n <;> rfl

theorem compact_exists (n : ℕ) (hn : 3 ≤ n) (h : n ≤ 130) :
    ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s,
      n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n :=
  row_sound (compactTable_ok n hn h)

end A084030Compact

namespace A084030Compact

open OMA.S_oeis_a084030

private theorem witnesses_small : (witnesses 1).card = 1 ∧ (witnesses 2).card = 1 := by
  constructor <;> decide

private theorem witnesses_many (n : ℕ) (hn : 3 ≤ n) : n ≤ (witnesses n).card := by
  have h : ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s,
        n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n := by
    by_cases hn130 : n ≤ 130
    · exact compact_exists n hn hn130
    · exact A084029.A084029_large n (by omega)
  obtain ⟨s, hs, hmem⟩ := h
  refine hs.trans (Finset.card_le_card ?_)
  intro N hN
  have hq := hmem N hN
  have hlt := Nat.lt_base_pow_length_digits (b := 10) (m := N) (by norm_num)
  rw [hq.2.1] at hlt
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hq⟩

theorem exact_result (n : ℕ) (hn : 0 < n) : ((witnesses n).card < n ↔ n = 2) := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · simp [witnesses_small.1]
    · simp [witnesses_small.2]
  · have hn2 : n ≠ 2 := by omega
    simp [hn2, Nat.not_lt.mpr (witnesses_many n hn3)]

end A084030Compact


theorem OMA.solution : OMA.R_oeis_a084030_R1.H1 := by
  intro n hn
  by_cases hn130 : n ≤ 130
  · exact A084030Compact.compact_exists n hn hn130
  · exact A084029.A084029_large n (by omega)
