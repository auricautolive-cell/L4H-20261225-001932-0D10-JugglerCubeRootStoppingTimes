import Juggler.Descent

namespace Juggler.Block000

private theorem checked1 : oddBlock 11 1 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2049 = true := by decide +kernel
private theorem checked3 : oddBlock 11 4097 = true := by decide +kernel
private theorem checked4 : oddBlock 11 6145 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1 ≤ i) (hi : i < 8193) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 4097
  ·
    by_cases cut1_2 : i < 2049
    ·
      exact oddBlockSound 11 1 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2049 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 6145
    ·
      exact oddBlockSound 11 4097 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 6145 checked4 i (by omega) (by omega)

end Juggler.Block000
