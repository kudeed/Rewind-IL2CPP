if (args.SequenceEqual(new[] { "--class-constrained-isinst-only" }))
{
    ClassConstrainedIsInstCases.Run();
    return;
}
if (args.SequenceEqual(new[] { "--b13-array-klass-only" }))
{
    ExactArrayKlassCases.Run();
    return;
}
if (args.Length == 2 && args[0] == "--runtime-isinst-full-fixture")
{
    RuntimeIsInstFullNativeCases.Run(args[1]);
    return;
}
if (args.Length != 0) throw new ArgumentException("Expected --b13-array-klass-only, --runtime-isinst-full-fixture PATH, or no arguments");
// New B3-only native contract, consumer proof and CLR output regression.
// No game model or native execution is used by this executable.
NativeShapeSmoke.Run();
ManagedIsInstConsumerSmoke.Run();
RuntimeIsInstEffectsCases.Run();
Console.WriteLine("ARM64_MANAGED_ISINST_SMOKE_PASS");
