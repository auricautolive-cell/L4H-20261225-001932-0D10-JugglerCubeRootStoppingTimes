import Juggler.Descent

namespace Juggler.Block248

private theorem checked1 : oddBlock 11 2031617 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2033665 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2035713 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2037761 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2031617 ≤ i) (hi : i < 2039809) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2035713
  ·
    by_cases cut1_2 : i < 2033665
    ·
      exact oddBlockSound 11 2031617 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2033665 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2037761
    ·
      exact oddBlockSound 11 2035713 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2037761 checked4 i (by omega) (by omega)

end Juggler.Block248
