import Flapjack

namespace Flapjack.Compiler.Backend.StackLang

def storeConstsStubLocation : Nat := gcStubLocation - 1

theorem gcStubLocation_eq : gcStubLocation = 4 := rfl

theorem storeConstsStubLocation_eq : storeConstsStubLocation = 3 := rfl

end Flapjack.Compiler.Backend.StackLang

namespace Flapjack

theorem raiseStubLocation_eq : raiseStubLocation = 5 := rfl

theorem storeConstsStubLocation_eq : storeConstsStubLocation = 6 := rfl

end Flapjack
