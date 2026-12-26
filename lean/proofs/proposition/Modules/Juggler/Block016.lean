import Juggler.Descent

namespace Juggler.Block016

private theorem checked1 : oddBlock 11 131073 = true := by decide +kernel
private theorem checked2 : oddBlock 11 133121 = true := by decide +kernel
private theorem checked3 : oddBlock 11 135169 = true := by decide +kernel
private theorem checked4 : oddBlock 11 137217 = true := by decide +kernel

theorem covered (i : Nat) (lo : 131073 ≤ i) (hi : i < 139265) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 135169
  ·
    by_cases cut1_2 : i < 133121
    ·
      exact oddBlockSound 11 131073 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 133121 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 137217
    ·
      exact oddBlockSound 11 135169 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 137217 checked4 i (by omega) (by omega)

end Juggler.Block016
