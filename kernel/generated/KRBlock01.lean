import KRB01S00Close
import KRB01S01Close
import KRB01S02Close
import KRB01S03Close
import KRB01S04Close
import KRB01S05Close
import KRB01S06Close
import KRB01S07Close
import KRB01S08Close
import KRB01S09Close
import KRB01S10Close
import KRB01S11Close
import KRB01S12Close
import KRB01S13Close
import KRB01S14Close
import KRB01S15Close
import KRB01S16Close
import KRB01S17Close
import KRB01S18Close
import KRB01S19Close
import KRB01S20Close
import KRB01S21Close
import KRB01S22Close
import KRB01S23Close
import KRB01S24Close
import KRB01S25Close
import KRB01S26Close
import KRB01S27Close
import KRB01S28Close
import KRB01S29Close
import KRB01S30Close
import KRB01S31Close

namespace KReplay
theorem block01 (i : Fin 32) : KMeansCentered.Certified (KMeansCentered.slab i) false true := by
  fin_cases i
  · exact slab01_00
  · exact slab01_01
  · exact slab01_02
  · exact slab01_03
  · exact slab01_04
  · exact slab01_05
  · exact slab01_06
  · exact slab01_07
  · exact slab01_08
  · exact slab01_09
  · exact slab01_10
  · exact slab01_11
  · exact slab01_12
  · exact slab01_13
  · exact slab01_14
  · exact slab01_15
  · exact slab01_16
  · exact slab01_17
  · exact slab01_18
  · exact slab01_19
  · exact slab01_20
  · exact slab01_21
  · exact slab01_22
  · exact slab01_23
  · exact slab01_24
  · exact slab01_25
  · exact slab01_26
  · exact slab01_27
  · exact slab01_28
  · exact slab01_29
  · exact slab01_30
  · exact slab01_31

#print axioms block01
end KReplay
