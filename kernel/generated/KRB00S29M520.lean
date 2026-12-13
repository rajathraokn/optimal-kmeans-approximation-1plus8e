import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr00_29_5200 : acceptsN false false ⟨15569256448,16106127360,0,17179869184,10737418240,12884901888,4294967296,8589934592⟩ [88] = true := by decide +kernel
theorem kr00_29_5201 : acceptsN false false ⟨15569256448,16106127360,0,17179869184,12884901888,17179869184,0,8589934592⟩ [88] = true := by decide +kernel
theorem kr00_29_5202 : acceptsN false false ⟨15569256448,16106127360,0,17179869184,8589934592,17179869184,8589934592,17179869184⟩ [88] = true := by decide +kernel

end KReplay
