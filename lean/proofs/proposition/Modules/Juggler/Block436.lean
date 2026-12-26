import Juggler.Descent

namespace Juggler.Block436

private theorem checked1 : oddBlock 11 3571713 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3573761 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3575809 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3577857 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3571713 ≤ i) (hi : i < 3579905) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3575809
  ·
    by_cases cut1_2 : i < 3573761
    ·
      exact oddBlockSound 11 3571713 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3573761 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3577857
    ·
      exact oddBlockSound 11 3575809 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3577857 checked4 i (by omega) (by omega)

end Juggler.Block436
