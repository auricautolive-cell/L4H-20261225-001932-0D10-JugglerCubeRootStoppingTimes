import Juggler.Descent

namespace Juggler.Block469

private theorem checked1 : oddBlock 11 3842049 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3844097 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3846145 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3848193 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3842049 ≤ i) (hi : i < 3850241) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3846145
  ·
    by_cases cut1_2 : i < 3844097
    ·
      exact oddBlockSound 11 3842049 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3844097 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3848193
    ·
      exact oddBlockSound 11 3846145 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3848193 checked4 i (by omega) (by omega)

end Juggler.Block469
