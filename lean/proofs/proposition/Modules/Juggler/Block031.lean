import Juggler.Descent

namespace Juggler.Block031

private theorem checked1 : oddBlock 11 253953 = true := by decide +kernel
private theorem checked2 : oddBlock 11 256001 = true := by decide +kernel
private theorem checked3 : oddBlock 11 258049 = true := by decide +kernel
private theorem checked4 : oddBlock 11 260097 = true := by decide +kernel

theorem covered (i : Nat) (lo : 253953 ≤ i) (hi : i < 262145) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 258049
  ·
    by_cases cut1_2 : i < 256001
    ·
      exact oddBlockSound 11 253953 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 256001 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 260097
    ·
      exact oddBlockSound 11 258049 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 260097 checked4 i (by omega) (by omega)

end Juggler.Block031
