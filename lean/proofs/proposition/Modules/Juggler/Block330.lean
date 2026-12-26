import Juggler.Descent

namespace Juggler.Block330

private theorem checked1 : oddBlock 11 2703361 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2705409 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2707457 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2709505 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2703361 ≤ i) (hi : i < 2711553) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2707457
  ·
    by_cases cut1_2 : i < 2705409
    ·
      exact oddBlockSound 11 2703361 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2705409 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2709505
    ·
      exact oddBlockSound 11 2707457 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2709505 checked4 i (by omega) (by omega)

end Juggler.Block330
