module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleCleanCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleColorRangeCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates01_1 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 1
    certificate :=
      { histogram := [0, 0, 1, 0, 0, 0, 0, 0, 0, 34]
        vertex := [(-2, -20)]
        degree := [((-2, 0, (0, false)), 1),
          ((0, 0, (-2, false)), -1),
          ((0, 4, (-2, false)), -1)]
        deficit := []
        oddRed := []
        wedge := []
        page := [] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates01_1_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates01_1 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates01_2 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 82968
    certificate :=
      { histogram := [0, 0, 3, 0, 0, 0, 0, 0, 0, 32]
        vertex := [(-2, 41168),
          (0, -73260)]
        degree := [((-2, 0, (-2, false)), 25395),
          ((-2, 4, (-2, false)), 25395),
          ((0, 0, (-2, false)), -36228),
          ((0, 0, (-2, true)), -25395),
          ((0, 0, (0, false)), 2250),
          ((0, 0, (0, true)), 1800),
          ((0, 4, (-2, false)), -36228),
          ((0, 4, (-2, true)), -25395),
          ((0, 4, (0, false)), 2250),
          ((0, 4, (0, true)), 1800),
          ((0, 8, (-2, false)), -36228),
          ((0, 8, (-2, true)), -25395),
          ((0, 8, (0, false)), -630)]
        deficit := [((0, 4), -225),
          ((0, 8), 135)]
        oddRed := []
        wedge := [((-2, (-2, false), (-2, false)), -51326),
          ((-2, (-2, false), (-2, true)), 25663),
          ((-2, (-2, false), (0, false)), -4854),
          ((-2, (-2, true), (-2, true)), -41168),
          ((0, (-2, false), (-2, true)), 4854),
          ((0, (-2, false), (0, true)), -225),
          ((0, (-2, true), (-2, true)), 10158),
          ((0, (-2, true), (0, true)), 5079),
          ((0, (0, false), (0, false)), -450)]
        page := [((-2, -2, false, false), 10158),
          ((-2, -2, false, true), -10158),
          ((-2, 0, false, false), -225),
          ((-2, 0, false, true), -4854),
          ((-2, 0, true, true), -5079),
          ((0, 0, false, false), 450),
          ((0, 0, true, false), 450)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates01_2_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates01_2 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates01_3 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 1033200
    certificate :=
      { histogram := [0, 0, 0, 6, 0, 0, 0, 0, 0, 29]
        vertex := [(-1, -2482200)]
        degree := [((-1, 1, (-1, false)), 772416),
          ((-1, 3, (-1, false)), 772416),
          ((-1, 3, (0, true)), -37800),
          ((-1, 5, (-1, false)), 772416),
          ((-1, 5, (0, true)), -37800),
          ((-1, 7, (-1, false)), 772416),
          ((-1, 7, (0, true)), -37800),
          ((0, 0, (-1, false)), -284464),
          ((0, 0, (-1, true)), 37800),
          ((0, 2, (-1, false)), -284464),
          ((0, 4, (-1, false)), -284464),
          ((0, 4, (0, false)), -48825),
          ((0, 6, (-1, false)), -284464),
          ((0, 8, (-1, false)), -284464)]
        deficit := [((-1, 1), -121176),
          ((-1, 3), -121176),
          ((-1, 5), -121176),
          ((-1, 7), -121176)]
        oddRed := []
        wedge := [((-1, (-1, false), (-1, false)), 50544),
          ((-1, (-1, false), (-1, true)), 95904),
          ((-1, (-1, false), (0, false)), -124168),
          ((-1, (-1, true), (-1, true)), -484704),
          ((-1, (0, false), (0, false)), 50032),
          ((0, (-1, false), (-1, false)), 242352),
          ((0, (-1, false), (-1, true)), 70888),
          ((0, (-1, false), (0, false)), -53280),
          ((0, (-1, false), (0, true)), -25016),
          ((0, (-1, true), (-1, true)), -292896),
          ((0, (-1, true), (0, true)), 95904)]
        page := [((-1, -1, false, false), -50544),
          ((-1, -1, false, true), 292896),
          ((-1, -1, true, false), -242352),
          ((-1, -1, true, true), 484704),
          ((-1, 0, false, false), 28264),
          ((-1, 0, false, true), -70888),
          ((-1, 0, true, false), 53280),
          ((-1, 0, true, true), -95904)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates01_3_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates01_3 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

def cleanTriangleCertificates01 : List CleanTriangleCertificate :=
  [cleanTriangleCertificates01_1, cleanTriangleCertificates01_2, cleanTriangleCertificates01_3]

theorem cleanTriangleCertificates01_checked : cleanTriangleCertificates01.all (cleanTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [cleanTriangleCertificates01, List.all_cons, List.all_nil, cleanTriangleCertificates01_1_checked, cleanTriangleCertificates01_2_checked, cleanTriangleCertificates01_3_checked, Bool.and_self]

#print axioms cleanTriangleCertificates01_checked

end LeapsInBounds.Proofs.BookRamsey611
