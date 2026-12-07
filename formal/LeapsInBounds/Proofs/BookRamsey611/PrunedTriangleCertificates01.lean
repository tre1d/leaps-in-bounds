module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePrunedCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleStateCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates01_1 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 1, 0, 6, 0, 0, 0, 0, 28]
        vertex := [(1, -2197535290)]
        degree := [((-2, 6, (0, true)), -684138345),
          ((0, 0, (1, true)), -435360765),
          ((0, 2, (1, true)), -808527135),
          ((0, 4, (-2, false)), -7958480),
          ((0, 4, (0, false)), -31833920),
          ((0, 4, (0, true)), -31833920),
          ((0, 4, (1, true)), -967992636),
          ((0, 6, (1, true)), -808527135),
          ((0, 8, (1, true)), -808527135),
          ((0, 10, (1, true)), -808527135),
          ((1, 3, (0, false)), -621943950),
          ((1, 3, (0, true)), 373166370),
          ((1, 5, (0, false)), -621943950),
          ((1, 7, (0, false)), -621943950)]
        deficit := [((0, 4), 7958480)]
        oddRed := [((1, 3), 62194395)]
        wedge := [((-2, (0, false), (1, false)), 435360765),
          ((-2, (0, true), (1, true)), -373166370),
          ((-2, (1, false), (1, false)), -1799491162),
          ((-2, (1, false), (1, true)), -990964027),
          ((-2, (1, true), (1, true)), -182436892),
          ((0, (-2, false), (1, false)), -373166370),
          ((0, (-2, true), (1, true)), 373166370),
          ((0, (0, false), (1, false)), 62194395),
          ((0, (1, false), (1, true)), -12438879),
          ((0, (1, true), (1, true)), -24877758),
          ((1, (-2, false), (0, true)), -373166370),
          ((1, (-2, false), (1, false)), 899745581),
          ((1, (-2, false), (1, true)), -95364739),
          ((1, (-2, true), (0, false)), 373166370),
          ((1, (-2, true), (1, false)), 91218446),
          ((1, (-2, true), (1, true)), 1086328766),
          ((1, (0, false), (1, false)), 62194395),
          ((1, (0, true), (1, false)), 12438879)]
        page := [((0, 1, false, false), -62194395),
          ((0, 1, true, false), -62194395)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates01_1_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates01_1 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates01_2 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 4, 2, 0, 0, 0, 0, 29]
        vertex := [(-1, -159068),
          (1, 248976)]
        degree := [((-1, 5, (1, true)), -56056),
          ((-1, 7, (1, false)), -56056),
          ((-1, 7, (1, true)), -223860),
          ((0, 2, (0, true)), -728),
          ((0, 4, (0, true)), -520),
          ((0, 6, (0, true)), -280),
          ((0, 8, (1, true)), -7098),
          ((1, 1, (-1, false)), -63882),
          ((1, 1, (-1, true)), 140322),
          ((1, 1, (0, false)), -7098),
          ((1, 1, (1, false)), -7098),
          ((1, 3, (-1, false)), -63882),
          ((1, 3, (-1, true)), -27482),
          ((1, 5, (-1, false)), -63882),
          ((1, 5, (-1, true)), -83538),
          ((1, 5, (1, true)), -1092)]
        deficit := [((1, 1), 7098)]
        oddRed := []
        wedge := [((-1, (-1, false), (1, false)), 61516),
          ((-1, (-1, false), (1, true)), -7098),
          ((-1, (-1, true), (1, false)), 55510),
          ((-1, (0, false), (0, false)), 598),
          ((-1, (0, false), (0, true)), 299),
          ((-1, (0, false), (1, false)), -6006),
          ((-1, (1, false), (1, true)), 6006),
          ((0, (-1, false), (0, false)), -299),
          ((0, (-1, false), (0, true)), -299),
          ((0, (-1, false), (1, false)), 6006),
          ((0, (-1, true), (1, true)), 7098),
          ((1, (-1, false), (-1, false)), -123032),
          ((1, (-1, false), (-1, true)), -48412),
          ((1, (-1, false), (1, true)), 1092),
          ((1, (-1, true), (-1, true)), 14196)]
        page := [((-1, 1, false, true), -7098),
          ((-1, 1, true, false), -6006),
          ((-1, 1, true, true), -7098),
          ((1, 1, true, false), -2184)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates01_2_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates01_2 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates01_3 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 3, 0, 2, 0, 0, 0, 0, 30]
        vertex := [(-2, -3580)]
        degree := [((-2, 2, (-2, false)), 120),
          ((-2, 4, (-2, false)), 90),
          ((-2, 4, (0, true)), -450),
          ((-2, 6, (-2, false)), 75),
          ((-2, 6, (0, true)), -450),
          ((-2, 6, (1, true)), -4275),
          ((0, 0, (-2, false)), -150),
          ((0, 0, (-2, true)), 450),
          ((0, 2, (-2, false)), -150),
          ((0, 4, (-2, false)), -150),
          ((0, 4, (0, true)), -15),
          ((0, 6, (-2, false)), -150),
          ((0, 6, (0, false)), -26),
          ((0, 6, (1, true)), -201),
          ((0, 8, (-2, false)), -150),
          ((0, 10, (-2, false)), -150),
          ((1, 3, (-2, true)), 2925),
          ((1, 5, (-2, true)), -1350),
          ((1, 7, (-2, true)), -1350)]
        deficit := []
        oddRed := []
        wedge := [((-2, (-2, false), (-2, false)), -30),
          ((-2, (-2, false), (1, false)), -2505),
          ((-2, (-2, false), (1, true)), -800),
          ((-2, (-2, true), (1, true)), -530),
          ((-2, (0, false), (0, false)), 30),
          ((-2, (1, false), (1, false)), 4390),
          ((-2, (1, false), (1, true)), 4460),
          ((0, (-2, false), (0, true)), -15),
          ((0, (-2, true), (1, true)), 270),
          ((0, (1, false), (1, false)), 750),
          ((0, (1, true), (1, true)), -750),
          ((1, (-2, false), (-2, true)), 530),
          ((1, (-2, false), (0, true)), -270),
          ((1, (-2, false), (1, false)), -4460),
          ((1, (-2, false), (1, true)), -6335),
          ((1, (-2, true), (-2, true)), 1600),
          ((1, (-2, true), (1, true)), 1875),
          ((1, (0, false), (1, false)), -375),
          ((1, (0, false), (1, true)), -375),
          ((1, (0, true), (1, false)), 375)]
        page := [((-2, -2, false, false), 30),
          ((-2, 0, false, false), -15),
          ((-2, 1, true, true), -270)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates01_3_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates01_3 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates01_4 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 0, 8, 0, 0, 0, 0, 27]
        vertex := [(0, -57022560)]
        degree := [((0, 0, (0, false)), 216775440),
          ((0, 0, (0, true)), 192689280),
          ((0, 2, (0, false)), 100776960),
          ((0, 2, (0, true)), 192689280),
          ((0, 4, (0, false)), 158873400),
          ((0, 6, (0, false)), 32250960),
          ((0, 8, (0, false)), -91527408),
          ((0, 8, (1, false)), -31135104),
          ((0, 8, (1, true)), -15567552),
          ((0, 10, (0, false)), -182299572),
          ((0, 10, (0, true)), -29019060),
          ((0, 10, (1, false)), -67937940),
          ((0, 10, (1, true)), -40762764),
          ((1, 5, (0, false)), -26671680),
          ((1, 5, (0, true)), 38818640),
          ((1, 5, (1, true)), -397544112),
          ((1, 7, (0, true)), 52154480),
          ((1, 7, (1, true)), -364204512)]
        deficit := [((0, 2), -24086160),
          ((0, 4), -9610650),
          ((0, 6), 6667920),
          ((0, 8), 14451696),
          ((0, 10), 20255508),
          ((1, 7), -6667920)]
        oddRed := []
        wedge := [((0, (0, false), (0, true)), -24086160),
          ((0, (0, false), (1, true)), -50163400),
          ((0, (0, true), (1, false)), 51086385),
          ((0, (1, false), (1, true)), 49095305),
          ((1, (0, false), (0, false)), -150345090),
          ((1, (0, false), (0, true)), 24086160),
          ((1, (0, false), (1, false)), -75172545),
          ((1, (0, true), (0, true)), 52154480),
          ((1, (0, true), (1, true)), 26077240),
          ((1, (1, false), (1, true)), 397544112),
          ((1, (1, true), (1, true)), -795088224)]
        page := [((0, 0, false, true), 48172320),
          ((0, 0, true, false), 48172320),
          ((0, 1, false, false), 75172545),
          ((0, 1, false, true), -75172545),
          ((0, 1, true, false), 26077240),
          ((0, 1, true, true), -26077240),
          ((1, 1, true, false), -795088224)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates01_4_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates01_4 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

def prunedTriangleCertificates01 : List PrunedTriangleCertificate :=
  [prunedTriangleCertificates01_1, prunedTriangleCertificates01_2, prunedTriangleCertificates01_3, prunedTriangleCertificates01_4]

theorem prunedTriangleCertificates01_checked : prunedTriangleCertificates01.all (prunedTriangleCertificateOK prunedTriangleStateTable) = true := by
  simp only [prunedTriangleCertificates01, List.all_cons, List.all_nil, prunedTriangleCertificates01_1_checked, prunedTriangleCertificates01_2_checked, prunedTriangleCertificates01_3_checked, prunedTriangleCertificates01_4_checked, Bool.and_self]

#print axioms prunedTriangleCertificates01_checked

end LeapsInBounds.Proofs.BookRamsey611
