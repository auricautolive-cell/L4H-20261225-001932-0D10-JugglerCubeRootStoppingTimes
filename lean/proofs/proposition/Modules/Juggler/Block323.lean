import Juggler.Descent

namespace Juggler.Block323

private theorem checked1 : oddBlock 11 2646017 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2648065 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2650113 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2652161 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2646017 ≤ i) (hi : i < 2654209) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2650113
  ·
    by_cases cut1_2 : i < 2648065
    ·
      exact oddBlockSound 11 2646017 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2648065 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2652161
    ·
      exact oddBlockSound 11 2650113 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2652161 checked4 i (by omega) (by omega)

end Juggler.Block323
