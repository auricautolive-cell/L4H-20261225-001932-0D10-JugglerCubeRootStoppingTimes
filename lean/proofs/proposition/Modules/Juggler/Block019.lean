import Juggler.Descent

namespace Juggler.Block019

private theorem checked1 : oddBlock 11 155649 = true := by decide +kernel
private theorem checked2 : oddBlock 11 157697 = true := by decide +kernel
private theorem checked3 : oddBlock 11 159745 = true := by decide +kernel
private theorem checked4 : oddBlock 11 161793 = true := by decide +kernel

theorem covered (i : Nat) (lo : 155649 ≤ i) (hi : i < 163841) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 159745
  ·
    by_cases cut1_2 : i < 157697
    ·
      exact oddBlockSound 11 155649 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 157697 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 161793
    ·
      exact oddBlockSound 11 159745 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 161793 checked4 i (by omega) (by omega)

end Juggler.Block019
