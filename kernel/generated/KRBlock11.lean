import KRB11S00Close
import KRB11S01Close
import KRB11S02Close
import KRB11S03Close
import KRB11S04Close
import KRB11S05Close
import KRB11S06Close
import KRB11S07Close
import KRB11S08Close
import KRB11S09Close
import KRB11S10Close
import KRB11S11Close
import KRB11S12Close
import KRB11S13Close
import KRB11S14Close
import KRB11S15Close
import KRB11S16Close
import KRB11S17Close
import KRB11S18Close
import KRB11S19Close
import KRB11S20Close
import KRB11S21Close
import KRB11S22Close
import KRB11S23Close
import KRB11S24Close
import KRB11S25Close
import KRB11S26Close
import KRB11S27Close
import KRB11S28Close
import KRB11S29Close
import KRB11S30Close
import KRB11S31Close

namespace KReplay
theorem block11 (i : Fin 32) : KMeansCentered.Certified (KMeansCentered.slab i) true true := by
  fin_cases i
  · exact slab11_00
  · exact slab11_01
  · exact slab11_02
  · exact slab11_03
  · exact slab11_04
  · exact slab11_05
  · exact slab11_06
  · exact slab11_07
  · exact slab11_08
  · exact slab11_09
  · exact slab11_10
  · exact slab11_11
  · exact slab11_12
  · exact slab11_13
  · exact slab11_14
  · exact slab11_15
  · exact slab11_16
  · exact slab11_17
  · exact slab11_18
  · exact slab11_19
  · exact slab11_20
  · exact slab11_21
  · exact slab11_22
  · exact slab11_23
  · exact slab11_24
  · exact slab11_25
  · exact slab11_26
  · exact slab11_27
  · exact slab11_28
  · exact slab11_29
  · exact slab11_30
  · exact slab11_31

#print axioms block11
end KReplay
