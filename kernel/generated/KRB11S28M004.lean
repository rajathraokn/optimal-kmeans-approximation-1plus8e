import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr11_28_40 : acceptsN true true ⟨15032385536,15569256448,0,17179869184,8589934592,17179869184,0,17179869184⟩ [68,67,68,88,67,68,88,78,90,90,88,88,88] = true := by decide +kernel

end KReplay
