import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr01_15_230 : acceptsN false true ⟨8053063680,8589934592,0,17179869184,8589934592,17179869184,8589934592,17179869184⟩ [88] = true := by decide +kernel

end KReplay
