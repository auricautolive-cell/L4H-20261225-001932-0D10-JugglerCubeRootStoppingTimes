import Juggler.Descent

namespace Juggler.Block081

private theorem checked1 : oddBlock 11 663553 = true := by decide +kernel
private theorem checked2 : oddBlock 11 665601 = true := by decide +kernel
private theorem checked3 : oddBlock 11 667649 = true := by decide +kernel
private theorem checked4 : oddBlock 11 669697 = true := by decide +kernel

theorem covered (i : Nat) (lo : 663553 ≤ i) (hi : i < 671745) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 667649
  ·
    by_cases cut1_2 : i < 665601
    ·
      exact oddBlockSound 11 663553 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 665601 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 669697
    ·
      exact oddBlockSound 11 667649 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 669697 checked4 i (by omega) (by omega)

end Juggler.Block081
