import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr01_14_230 : acceptsN false true ⟨7516192768,8053063680,0,17179869184,12884901888,17179869184,4294967296,8589934592⟩ [88] = true := by decide +kernel
theorem kr01_14_231 : acceptsN false true ⟨7516192768,8053063680,0,17179869184,8589934592,17179869184,8589934592,17179869184⟩ [88] = true := by decide +kernel

end KReplay
