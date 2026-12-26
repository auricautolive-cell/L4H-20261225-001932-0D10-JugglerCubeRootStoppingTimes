import Juggler.Descent

namespace Juggler.Block384

private theorem checked1 : oddBlock 11 3145729 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3147777 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3149825 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3151873 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3145729 ≤ i) (hi : i < 3153921) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3149825
  ·
    by_cases cut1_2 : i < 3147777
    ·
      exact oddBlockSound 11 3145729 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3147777 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3151873
    ·
      exact oddBlockSound 11 3149825 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3151873 checked4 i (by omega) (by omega)

end Juggler.Block384
