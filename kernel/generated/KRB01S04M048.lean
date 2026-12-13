import ReplayCore

namespace KReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem kr01_04_480 : acceptsN false true ⟨2147483648,2684354560,0,17179869184,12884901888,17179869184,4294967296,8589934592⟩ [88] = true := by decide +kernel
theorem kr01_04_481 : acceptsN false true ⟨2147483648,2684354560,0,17179869184,8589934592,17179869184,8589934592,17179869184⟩ [88] = true := by decide +kernel

end KReplay
