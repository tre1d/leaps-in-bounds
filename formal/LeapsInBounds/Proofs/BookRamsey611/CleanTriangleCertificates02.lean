module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleCleanCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleColorRangeCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates02_1 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 4481631074882
    certificate :=
      { histogram := [0, 0, 1, 2, 0, 0, 0, 0, 0, 32]
        vertex := [(-2, -78368979240576)]
        degree := [((-2, 0, (-1, false)), 19487963959312),
          ((-2, 0, (0, true)), 1263807270839),
          ((-2, 2, (-1, false)), 19487963959312),
          ((-2, 2, (-1, true)), 15978213958410),
          ((-1, 3, (0, false)), -38324854872),
          ((0, 0, (-1, true)), 348828131025),
          ((0, 2, (-2, true)), 461218783560),
          ((0, 2, (-1, true)), 348828131025),
          ((0, 4, (-2, true)), -802588487279),
          ((0, 4, (-1, true)), 348828131025),
          ((0, 6, (-2, true)), -802588487279),
          ((0, 6, (-1, true)), 348828131025)]
        deficit := [((-2, 2), -3195642791682)]
        oddRed := []
        wedge := [((-2, (-1, false), (-1, false)), 5718518679852),
          ((-2, (-1, false), (-1, true)), 2937786142231),
          ((-2, (-1, false), (0, false)), 966887203603),
          ((-2, (-1, false), (0, true)), -302995752401),
          ((-2, (-1, true), (0, false)), 1320095922678),
          ((-1, (-2, false), (-1, false)), -2937786142231),
          ((-1, (-2, false), (-1, true)), -2859259339926),
          ((-1, (-2, true), (-1, true)), -3195642791682),
          ((-1, (-1, false), (0, false)), -113255342524),
          ((-1, (-1, false), (0, true)), -9343984771),
          ((-1, (0, false), (0, false)), 18687969542),
          ((0, (-2, false), (-1, false)), -1320095922678),
          ((0, (-2, false), (-1, true)), -1089486530898),
          ((0, (-2, false), (0, false)), -161426574246),
          ((0, (-2, true), (-1, false)), 141569178155),
          ((0, (-2, true), (-1, true)), -2814120236976),
          ((0, (-2, true), (0, true)), 230609391780),
          ((0, (-1, false), (0, false)), -122599327295),
          ((0, (-1, false), (0, true)), -9343984771),
          ((0, (-1, true), (0, true)), 150913162926)]
        page := [((-2, -1, false, false), 78526802305),
          ((-2, -1, false, true), 3117115989377),
          ((-2, -1, true, true), 3195642791682),
          ((-2, 0, false, false), 161426574246),
          ((-2, 0, false, true), -230609391780),
          ((-2, 0, true, false), 161426574246),
          ((-2, 0, true, true), -230609391780),
          ((-1, 0, false, false), 113255342524),
          ((-1, 0, false, true), -141569178155),
          ((-1, 0, true, false), 122599327295),
          ((-1, 0, true, true), -150913162926)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates02_1_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates02_1 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates02_2 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 10
    cleanWeight := 7977900
    certificate :=
      { histogram := [0, 0, 0, 4, 0, 0, 0, 0, 0, 31]
        vertex := [(-1, -20742540)]
        degree := [((-1, 1, (-1, false)), 9891000),
          ((-1, 1, (-1, true)), 7825900),
          ((-1, 3, (-1, false)), 9866241),
          ((-1, 3, (-1, true)), 6255079),
          ((-1, 5, (-1, false)), 9891000),
          ((-1, 5, (-1, true)), 7825900),
          ((0, 0, (-1, false)), -1009560),
          ((0, 0, (0, false)), 165060),
          ((0, 0, (0, true)), 146720),
          ((0, 2, (-1, false)), -1009560),
          ((0, 2, (0, false)), 165060),
          ((0, 2, (0, true)), 146720),
          ((0, 4, (-1, false)), -1009560),
          ((0, 4, (0, true)), -18340),
          ((0, 6, (-1, false)), -1009560),
          ((0, 6, (0, false)), 165060),
          ((0, 6, (0, true)), 146720)]
        deficit := [((-1, 1), -1413000),
          ((-1, 3), -1404747),
          ((-1, 5), -1413000),
          ((0, 2), -18340),
          ((0, 4), 22925),
          ((0, 6), -18340)]
        oddRed := [((-1, 3), 1546062)]
        wedge := [((-1, (-1, false), (-1, true)), -152180),
          ((-1, (-1, false), (0, true)), -521720),
          ((-1, (-1, true), (-1, true)), -2521640),
          ((-1, (0, false), (0, false)), 69560),
          ((0, (-1, false), (-1, false)), -304360),
          ((0, (-1, false), (-1, true)), 316420),
          ((0, (-1, false), (0, false)), -186960),
          ((0, (-1, false), (0, true)), -53120),
          ((0, (-1, true), (-1, true)), -1782560),
          ((0, (-1, true), (0, false)), -18340),
          ((0, (-1, true), (0, true)), 369540),
          ((0, (0, false), (0, true)), -18340)]
        page := [((-1, -1, false, true), 2826000),
          ((-1, -1, true, false), 304360),
          ((-1, -1, true, true), 2521640),
          ((-1, 0, false, false), 152180),
          ((-1, 0, false, true), -316420),
          ((-1, 0, true, false), 205300),
          ((-1, 0, true, true), -369540),
          ((0, 0, false, true), 36680),
          ((0, 0, true, false), 36680)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates02_2_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates02_2 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates02_3 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 2750566203900
    certificate :=
      { histogram := [0, 0, 0, 8, 0, 0, 0, 0, 0, 27]
        vertex := [(-1, -5710629308625)]
        degree := [((-1, 1, (-1, false)), 1291483376775),
          ((-1, 1, (-1, true)), 341587089000),
          ((-1, 1, (0, true)), 361558518300),
          ((-1, 3, (-1, false)), 1447024889250),
          ((-1, 3, (-1, true)), 500129487000),
          ((-1, 5, (-1, false)), 946895402250),
          ((-1, 7, (-1, false)), 1447024889250),
          ((-1, 7, (-1, true)), 500129487000),
          ((-1, 9, (-1, false)), 358234301925),
          ((-1, 9, (-1, true)), -277578075375),
          ((0, 0, (-1, true)), 581132825775),
          ((0, 0, (0, false)), 350365707000),
          ((0, 0, (0, true)), 280292565600),
          ((0, 2, (-1, true)), 219574307475),
          ((0, 2, (0, false)), 350365707000),
          ((0, 2, (0, true)), 280292565600),
          ((0, 4, (-1, true)), 219574307475),
          ((0, 4, (0, false)), 212903014716),
          ((0, 4, (0, true)), 142829873316),
          ((0, 6, (-1, true)), 219574307475),
          ((0, 6, (0, false)), 105596739900),
          ((0, 8, (0, true)), 61313998725)]
        deficit := [((-1, 1), 10839023550),
          ((-1, 3), -144702488925),
          ((-1, 5), -44676591525),
          ((-1, 7), -144702488925),
          ((-1, 9), 10839023550),
          ((0, 2), -35036570700),
          ((0, 4), -670897629),
          ((0, 6), 5758257150),
          ((0, 8), 8759142675),
          ((0, 10), 3892952300)]
        oddRed := [((-1, 1), 3000885525)]
        wedge := [((-1, (-1, false), (-1, false)), -289404977850),
          ((-1, (-1, false), (-1, true)), 189379080450),
          ((-1, (-1, false), (0, false)), -267771745350),
          ((-1, (-1, true), (-1, true)), -378758160900),
          ((-1, (0, false), (0, false)), 112703357250),
          ((0, (-1, false), (-1, false)), 89353183050),
          ((0, (-1, false), (-1, true)), 97990831125),
          ((0, (-1, false), (0, false)), -169780914225),
          ((0, (-1, false), (0, true)), -91388249325),
          ((0, (-1, true), (0, true)), 189379080450),
          ((0, (0, false), (0, false)), -70073141400)]
        page := [((-1, -1, false, false), 289404977850),
          ((-1, -1, true, false), -89353183050),
          ((-1, -1, true, true), 378758160900),
          ((-1, 0, false, false), 78392664900),
          ((-1, 0, false, true), -97990831125),
          ((-1, 0, true, false), 169780914225),
          ((-1, 0, true, true), -189379080450),
          ((0, 0, false, false), 70073141400),
          ((0, 0, true, false), 70073141400)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates02_3_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates02_3 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

def cleanTriangleCertificates02 : List CleanTriangleCertificate :=
  [cleanTriangleCertificates02_1, cleanTriangleCertificates02_2, cleanTriangleCertificates02_3]

theorem cleanTriangleCertificates02_checked : cleanTriangleCertificates02.all (cleanTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [cleanTriangleCertificates02, List.all_cons, List.all_nil, cleanTriangleCertificates02_1_checked, cleanTriangleCertificates02_2_checked, cleanTriangleCertificates02_3_checked, Bool.and_self]

#print axioms cleanTriangleCertificates02_checked

end LeapsInBounds.Proofs.BookRamsey611
