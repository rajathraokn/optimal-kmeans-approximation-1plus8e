import KRB00S00Close
import KRB00S01Close
import KRB00S02Close
import KRB00S03Close
import KRB00S04Close
import KRB00S05Close
import KRB00S06Close
import KRB00S07Close
import KRB00S08Close
import KRB00S09Close
import KRB00S10Close
import KRB00S11Close
import KRB00S12Close
import KRB00S13Close
import KRB00S14Close
import KRB00S15Close
import KRB00S16Close
import KRB00S17Close
import KRB00S18Close
import KRB00S19Close
import KRB00S20Close
import KRB00S21Close
import KRB00S22Close
import KRB00S23Close
import KRB00S24Close
import KRB00S25Close
import KRB00S26Close
import KRB00S27Close
import KRB00S28Close
import KRB00S29Close
import KRB00S30Close
import KRB00S31Close

namespace KReplay
theorem block00 (i : Fin 32) : KMeansCentered.Certified (KMeansCentered.slab i) false false := by
  fin_cases i
  · exact slab00_00
  · exact slab00_01
  · exact slab00_02
  · exact slab00_03
  · exact slab00_04
  · exact slab00_05
  · exact slab00_06
  · exact slab00_07
  · exact slab00_08
  · exact slab00_09
  · exact slab00_10
  · exact slab00_11
  · exact slab00_12
  · exact slab00_13
  · exact slab00_14
  · exact slab00_15
  · exact slab00_16
  · exact slab00_17
  · exact slab00_18
  · exact slab00_19
  · exact slab00_20
  · exact slab00_21
  · exact slab00_22
  · exact slab00_23
  · exact slab00_24
  · exact slab00_25
  · exact slab00_26
  · exact slab00_27
  · exact slab00_28
  · exact slab00_29
  · exact slab00_30
  · exact slab00_31

#print axioms block00
end KReplay
