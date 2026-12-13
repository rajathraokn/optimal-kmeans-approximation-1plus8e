import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr11_20_90 : acceptsN true true ⟨10737418240,11274289152,0,17179869184,8589934592,17179869184,0,17179869184⟩ [68,67,68,88,67,68,88,78,90,90,88,88,88] = true := by decide +kernel

end KReplay
